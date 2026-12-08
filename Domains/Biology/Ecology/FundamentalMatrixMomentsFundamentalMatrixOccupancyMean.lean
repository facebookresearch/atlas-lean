/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Matrix.Normed

/-!
# Occupancy times from the fundamental matrix

A life cycle with finitely many living stages and an absorbing state, death, is an
absorbing Markov chain. Let `U` be the transient matrix: `U i j` is the probability that a
living individual in stage `j` is alive and in stage `i` one time step later, with spectral
radius below `1`. A path from a starting stage `j` is the list `l` of living stages the
individual visits after `j`, at times `1, …, k - 1`, before absorption at time `k`.
`pathWeight U j l` is its probability: the product of the transition entries along the path
times the death probability `1 - ∑ i, U i x_{k-1}` at its last stage. The occupancy count
`occCount j l i` is the number of time steps the path `l` spends in stage `i`.

The fundamental matrix `N = (I - U)⁻¹` (`fundamentalMatrix`) exists, and its entries are
the expected occupancy times (`fundamentalMatrix_occupancy_mean`).

Sources: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell, "Interacting
effects of unobserved heterogeneity and individual stochasticity in the life history of the southern
fulmar", Journal of Animal Ecology (2018), Section 3.4.1, "Longevity and stage occupancy", Eq.
(4), doi:10.1111/1365-2656.12752, which credits the formula to H. Caswell, Matrix Population
Models, 2nd ed. (2001), H. Caswell, "Applications of Markov chains in demography" (2006), and H.
Caswell, "Stage, age and individual stochasticity in demography", Oikos 118 (2009). -/

@[expose] public section

namespace WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted

open scoped Topology

/-- **Weight of a chain path.** For the transient matrix `U`, `pathWeight U j l` is the weight
of the path from stage `j` through the living stages `l = [x_1, …, x_{k-1}]` followed by
absorption: the product of the entries `U x_{t+1} x_t` along the path times
`1 - ∑ i, U i x_{k-1}` at its last stage (`1 - ∑ i, U i j` when `l = []`). -/
def pathWeight {S : Type*} [Fintype S] [DecidableEq S] (U : Matrix S S ℝ) (j : S) :
    List S → ℝ
  | [] => 1 - ∑ i, U i j
  | x :: l => U x j * pathWeight U x l

/-- **Occupancy count along a path.** `occCount j l i` is the number of time steps the path
`l` from the starting stage `j` spends in stage `i`: the count of `i` in `j :: l` (the
states at times `0, …, k - 1` for a path of length `k - 1`, absorbed at time `k`). -/
def occCount {S : Type*} [Fintype S] [DecidableEq S] (j : S) (l : List S) (i : S) : ℕ :=
  (j :: l).count i

/-- **Fundamental matrix** `N = (I - U)⁻¹` of the transient matrix `U` (Jenouvrier et al.
2018, Eq. (4)), with Lean's matrix inverse, which is `0` when `1 - U` is not invertible. -/
noncomputable def fundamentalMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 - U)⁻¹

/-- The death probabilities `1 - ∑ i, U i j` are nonnegative under the column-sum bound. -/
private theorem death_nonneg {S : Type*} [Fintype S]
    (U : Matrix S S ℝ) (hUsub : ∀ j, ∑ i, U i j ≤ 1) (j : S) :
    0 ≤ 1 - ∑ i, U i j :=
  sub_nonneg.mpr (hUsub j)

/-- Unfolding of `pathWeight` on the empty path. -/
private theorem pathWeight_nil {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (j : S) : pathWeight U j [] = 1 - ∑ i, U i j :=
  rfl

/-- Unfolding of `pathWeight` on a cons path. -/
private theorem pathWeight_cons {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (j x : S) (l : List S) :
    pathWeight U j (x :: l) = U x j * pathWeight U x l :=
  rfl

/-- Path weights are nonnegative for a nonnegative transient matrix with column sums
at most `1`. -/
private theorem pathWeight_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1) (j : S) (l : List S) :
    0 ≤ pathWeight U j l := by
  induction l generalizing j with
  | nil => rw [pathWeight_nil]; exact death_nonneg U hUsub j
  | cons x l ih => rw [pathWeight_cons]; exact mul_nonneg (hU0 x j) (ih x)

/-- Splitting the occupancy count at the head of a cons path. -/
private theorem occCount_cons_add {S : Type*} [Fintype S] [DecidableEq S]
    (j x : S) (l : List S) (i : S) :
    occCount j (x :: l) i = (if j = i then 1 else 0) + occCount x l i := by
  by_cases h : j = i
  · subst h
    simp [occCount, List.count_cons_self, add_comm]
  · simp [occCount, List.count_cons_of_ne h, h]

/-- The occupancy count on the empty path is the initial-stage indicator. -/
private theorem occCount_nil {S : Type*} [Fintype S] [DecidableEq S]
    (j i : S) : occCount j [] i = (if j = i then 1 else 0) := by
  by_cases h : j = i
  · subst h; simp [occCount]
  · simp [occCount, List.count_cons_of_ne h, h]

/-- The weight of length-`0` paths from `j` is the death probability at `j`. -/
private theorem fiberWeight_zero {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (j : S) :
    ∑ f : Fin 0 → S, pathWeight U j (List.ofFn f) = 1 - ∑ i, U i j := by
  have huniq : ∀ x : Fin 0 → S, x = default := fun x => Unique.uniq inferInstance x
  rw [Finset.sum_eq_single (default : Fin 0 → S)
    (fun x _ hx => absurd (huniq x) hx) (fun h => absurd (Finset.mem_univ _) h),
    List.ofFn_zero, pathWeight_nil]

/-- The `d`-weighted column sum of the identity matrix is the death probability. -/
private theorem sum_one_mul_death {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (j : S) :
    (∑ a, (1 : Matrix S S ℝ) a j * (1 - ∑ i, U i a)) = 1 - ∑ i, U i j := by
  rw [Finset.sum_eq_single j (fun a _ haj => by simp [haj])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- The total weight of length-`m` paths from `j` is the `d`-weighted column sum of `U ^ m`,
where `d a = 1 - ∑ i, U i a` is the death probability at `a`. -/
private theorem fiberWeight_sum {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (m : ℕ) (j : S) :
    ∑ f : Fin m → S, pathWeight U j (List.ofFn f)
      = ∑ a, (U ^ m) a j * (1 - ∑ i, U i a) := by
  induction m generalizing j with
  | zero =>
    rw [fiberWeight_zero, pow_zero]
    exact (sum_one_mul_death U j).symm
  | succ m ih =>
    have hsum : ∀ g : (Fin (m + 1) → S) → ℝ, ∑ f, g f
        = ∑ x0 : S, ∑ rest : Fin m → S, g (Fin.cons x0 rest) := by
      intro g
      rw [← (Fin.consEquiv (fun _ => S)).sum_comp g, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x0 _
      apply Finset.sum_congr rfl
      intro rest _
      rfl
    rw [hsum]
    simp only [List.ofFn_cons, pathWeight_cons, ← Finset.mul_sum, ih]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring

open scoped ENNReal NNReal in
/-- Gelfand bound on the entries of powers: below spectral radius `1` there is `r < 1`
with every entry of `U ^ m` eventually at most `r ^ m`. -/
private theorem eventually_pow_entry_le {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      Filter.Eventually (fun m => ∀ a b, (U ^ m) a b ≤ r ^ m) Filter.atTop := by
  let _ : NormedRing (Matrix S S ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix S S ℂ) := Matrix.linftyOpNormedAlgebra
  have _ : CompleteSpace (Matrix S S ℂ) := FiniteDimensional.completeSpace ℂ _
  set a : Matrix S S ℂ := U.map Complex.ofReal with ha
  have hρ' : spectralRadius ℂ a < 1 := hρ
  have hfin : spectralRadius ℂ a ≠ ∞ := ne_top_of_lt (lt_trans hρ' ENNReal.one_lt_top)
  have hcoe : ENNReal.ofReal (spectralRadius ℂ a).toReal = spectralRadius ℂ a :=
    ENNReal.ofReal_toReal hfin
  have hs1 : (spectralRadius ℂ a).toReal < 1 := by
    have h' : ENNReal.ofReal (spectralRadius ℂ a).toReal < 1 := by
      rw [hcoe]
      exact hρ'
    rw [← ENNReal.ofReal_one] at h'
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mp h'
  obtain ⟨r, hsr, hr1⟩ := exists_between hs1
  have hrpos : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hsr
  have hr0nn : 0 ≤ r := le_of_lt hrpos
  have hρr : spectralRadius ℂ a < ENNReal.ofReal r := by
    rw [← hcoe]
    exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr hsr
  have hev :=
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually_lt_const hρr
  have hev2 := hev.and (Filter.eventually_ge_atTop 1)
  refine ⟨r, hr0nn, hr1, ?_⟩
  filter_upwards [hev2] with k ⟨hk, hk1⟩
  have hnorm : ‖a ^ k‖ ≤ r ^ k := by
    have h2 : ‖a ^ k‖ ^ (1 / (k : ℝ)) < r :=
      (ENNReal.ofReal_lt_ofReal_iff hrpos).mp hk
    have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk1
    have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) (1 / (k : ℝ))) h2
      (Nat.cast_pos.mpr hk0)
    have hLHS : (‖a ^ k‖ ^ (1 / (k : ℝ))) ^ ((k : ℕ) : ℝ) = ‖a ^ k‖ := by
      rw [← Real.rpow_mul (norm_nonneg _),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hk0)), Real.rpow_one]
    rw [hLHS, Real.rpow_natCast] at h3
    exact le_of_lt h3
  intro a_ b_
  have hentry : ‖(a ^ k) a_ b_‖ ≤ ‖a ^ k‖ := by
    have h1 : ‖(a ^ k) a_ b_‖₊ ≤ ∑ j', ‖(a ^ k) a_ j'‖₊ :=
      Finset.single_le_sum (f := fun j' => ‖(a ^ k) a_ j'‖₊) (s := (Finset.univ : Finset S))
        (fun (x : S) (_ : x ∈ Finset.univ) => (zero_le : 0 ≤ ‖(a ^ k) a_ x‖₊))
        (Finset.mem_univ b_)
    have h2 : (∑ j', ‖(a ^ k) a_ j'‖₊) ≤ ‖a ^ k‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i => ∑ j, ‖(a ^ k) i j‖₊) (Finset.mem_univ a_)
    have hle : ‖(a ^ k) a_ b_‖₊ ≤ ‖a ^ k‖₊ := h1.trans h2
    exact_mod_cast hle
  have hval : (a ^ k) a_ b_ = Complex.ofReal ((U ^ k) a_ b_) := by
    have h : (U.map Complex.ofReal) ^ k = ((U ^ k).map Complex.ofReal) :=
      (map_pow Complex.ofRealHom.mapMatrix U k).symm
    rw [ha, h]
    rfl
  have hle1 : (U ^ k) a_ b_ ≤ ‖Complex.ofReal ((U ^ k) a_ b_)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  rw [hval] at hentry
  exact le_trans hle1 (le_trans hentry hnorm)

/-- Fiber weights are bounded by the uniform entry bound times the number of stages. -/
private theorem fiberWeight_le_of_entry_le {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1) (j : S) (m : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (h : ∀ a b, (U ^ m) a b ≤ r ^ m) :
    ∑ f : Fin m → S, pathWeight U j (List.ofFn f) ≤ (Fintype.card S : ℝ) * r ^ m := by
  rw [fiberWeight_sum]
  have hcard : ∀ a : S, (U ^ m) a j * (1 - ∑ i, U i a) ≤ r ^ m * 1 := by
    intro a
    have h1 : (U ^ m) a j ≤ r ^ m := h a j
    have h2 : (1 - ∑ i, U i a) ≤ 1 := by
      have hnn : 0 ≤ ∑ i, U i a := Finset.sum_nonneg fun i _ => hU0 i a
      linarith
    have hd0 : 0 ≤ 1 - ∑ i, U i a := death_nonneg U hUsub a
    have hrm : 0 ≤ r ^ m := pow_nonneg hr0 m
    calc (U ^ m) a j * (1 - ∑ i, U i a) ≤ r ^ m * (1 - ∑ i, U i a) :=
          mul_le_mul_of_nonneg_right h1 hd0
      _ ≤ r ^ m * 1 := mul_le_mul_of_nonneg_left h2 hrm
  calc ∑ a, (U ^ m) a j * (1 - ∑ i, U i a) ≤ ∑ _a : S, r ^ m * 1 :=
        Finset.sum_le_sum fun a _ => hcard a
    _ = (Fintype.card S : ℝ) * r ^ m := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Occupancy-weighted fiber sums are bounded by the fiber weight times `m + 1`. -/
private theorem fiberOcc_le {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1) (m : ℕ) (i j : S) :
    ∑ y : Fin m → S, pathWeight U j (List.ofFn y) * (occCount j (List.ofFn y) i : ℝ)
      ≤ (∑ f : Fin m → S, pathWeight U j (List.ofFn f)) * ((m : ℝ) + 1) := by
  have hcount : ∀ y : Fin m → S, (occCount j (List.ofFn y) i : ℝ) ≤ (m : ℝ) + 1 := by
    intro y
    have hle : occCount j (List.ofFn y) i ≤ m + 1 := by
      have h1 : (j :: List.ofFn y).count i ≤ (j :: List.ofFn y).length :=
        List.count_le_length
      rw [List.length_cons, List.length_ofFn] at h1
      exact h1
    exact_mod_cast hle
  calc ∑ y : Fin m → S, pathWeight U j (List.ofFn y) * (occCount j (List.ofFn y) i : ℝ)
        ≤ ∑ y : Fin m → S, pathWeight U j (List.ofFn y) * ((m : ℝ) + 1) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcount y)
            (pathWeight_nonneg U hU0 hUsub j (List.ofFn y))
      _ = (∑ f : Fin m → S, pathWeight U j (List.ofFn f)) * ((m : ℝ) + 1) :=
          (Finset.sum_mul _ _ _).symm

/-- The path weights from any stage are summable over all finite paths. -/
private theorem summable_pathWeight {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    Summable (fun l : List S => pathWeight U j l) := by
  obtain ⟨r, hr0, hr1, hev⟩ := eventually_pow_entry_le U hρ
  have hsig : Summable (fun p : Σ n, Fin n → S => pathWeight U j (List.ofFn p.2)) := by
    have h := summable_sigma_of_nonneg
      (f := fun p : Σ n, Fin n → S => pathWeight U j (List.ofFn p.2))
      (fun p => pathWeight_nonneg U hU0 hUsub j (List.ofFn p.2))
    apply h.mpr
    constructor
    · intro m
      exact Summable.of_finite
    · have hpt : ∀ m : ℕ, (∑' y : Fin m → S,
            (fun p : Σ n, Fin n → S => pathWeight U j (List.ofFn p.2)) ⟨m, y⟩)
          = ∑ a, (U ^ m) a j * (1 - ∑ i, U i a) := by
        intro m
        rw [tsum_fintype]
        change ∑ y : Fin m → S, pathWeight U j (List.ofFn y) = _
        exact fiberWeight_sum U m j
      have hF : Summable (fun m : ℕ => ∑ a, (U ^ m) a j * (1 - ∑ i, U i a)) := by
        have hgeom : Summable (fun m : ℕ => (Fintype.card S : ℝ) * r ^ m) :=
          Summable.mul_left _ (summable_geometric_of_lt_one hr0 hr1)
        refine Summable.of_norm_bounded_eventually_nat hgeom ?_
        filter_upwards [hev] with m hm
        have hnn : 0 ≤ ∑ a, (U ^ m) a j * (1 - ∑ i, U i a) :=
          Finset.sum_nonneg fun a _ => mul_nonneg
            (Matrix.pow_apply_nonneg hU0 m a j) (death_nonneg U hUsub a)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hle := fiberWeight_le_of_entry_le U hU0 hUsub j m r hr0 (fun a b => hm a b)
        rw [fiberWeight_sum] at hle
        exact hle
      exact Summable.congr hF (fun m => (hpt m).symm)
  refine ((List.equivSigmaTuple (α := S)).symm.summable_iff).mp ?_
  exact Summable.congr hsig (fun p => rfl)

/-- The occupancy-weighted path weights are summable over all finite paths. -/
private theorem summable_occWeight {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (i j : S) :
    Summable (fun l : List S => pathWeight U j l * (occCount j l i : ℝ)) := by
  obtain ⟨r, hr0, hr1, hev⟩ := eventually_pow_entry_le U hρ
  have hsig : Summable (fun p : Σ n, Fin n → S =>
      pathWeight U j (List.ofFn p.2) * (occCount j (List.ofFn p.2) i : ℝ)) := by
    have h := summable_sigma_of_nonneg
      (f := fun p : Σ n, Fin n → S =>
        pathWeight U j (List.ofFn p.2) * (occCount j (List.ofFn p.2) i : ℝ))
      (fun p => mul_nonneg (pathWeight_nonneg U hU0 hUsub j (List.ofFn p.2))
        (Nat.cast_nonneg _))
    apply h.mpr
    constructor
    · intro m
      exact Summable.of_finite
    · have hpt : ∀ m : ℕ, (∑' y : Fin m → S,
            (fun p : Σ n, Fin n → S =>
              pathWeight U j (List.ofFn p.2) * (occCount j (List.ofFn p.2) i : ℝ)) ⟨m, y⟩)
          = ∑ y : Fin m → S,
            pathWeight U j (List.ofFn y) * (occCount j (List.ofFn y) i : ℝ) := by
        intro m
        rw [tsum_fintype]
      have hF : Summable (fun m : ℕ => ∑ y : Fin m → S,
          pathWeight U j (List.ofFn y) * (occCount j (List.ofFn y) i : ℝ)) := by
        have hr1' : ‖r‖ < 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg hr0]
          exact hr1
        have h1 : Summable (fun m : ℕ => (m : ℝ) * r ^ m) := by
          have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr1'
          refine Summable.congr h (fun m => by simp)
        have h0 : Summable (fun m : ℕ => r ^ m) := summable_geometric_of_lt_one hr0 hr1
        have hgeom : Summable (fun m : ℕ =>
            (Fintype.card S : ℝ) * ((m : ℝ) * r ^ m + r ^ m)) :=
          Summable.mul_left _ (h1.add h0)
        refine Summable.of_norm_bounded_eventually_nat hgeom ?_
        filter_upwards [hev] with m hm
        have hnn : 0 ≤ ∑ y : Fin m → S,
            pathWeight U j (List.ofFn y) * (occCount j (List.ofFn y) i : ℝ) :=
          Finset.sum_nonneg fun y _ => mul_nonneg
            (pathWeight_nonneg U hU0 hUsub j (List.ofFn y)) (Nat.cast_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hW := fiberWeight_le_of_entry_le U hU0 hUsub j m r hr0 (fun a b => hm a b)
        have hE := fiberOcc_le U hU0 hUsub m i j
        calc ∑ y : Fin m → S,
                pathWeight U j (List.ofFn y) * (occCount j (List.ofFn y) i : ℝ)
              ≤ (∑ f : Fin m → S, pathWeight U j (List.ofFn f)) * ((m : ℝ) + 1) := hE
            _ ≤ ((Fintype.card S : ℝ) * r ^ m) * ((m : ℝ) + 1) := by
                apply mul_le_mul_of_nonneg_right hW
                positivity
            _ = (Fintype.card S : ℝ) * ((m : ℝ) * r ^ m + r ^ m) := by ring
      exact Summable.congr hF (fun m => (hpt m).symm)
  refine ((List.equivSigmaTuple (α := S)).symm.summable_iff).mp ?_
  exact Summable.congr hsig (fun p => rfl)

/-- Lists split into head-tail pairs and the empty list. -/
private def consListEquiv (S : Type*) : (S × List S) ⊕ Unit ≃ List S where
  toFun := fun | Sum.inl (x, l) => x :: l | Sum.inr () => []
  invFun := fun | [] => Sum.inr () | x :: l => Sum.inl (x, l)
  left_inv := fun | Sum.inl _ => rfl | Sum.inr () => rfl
  right_inv := fun | [] => rfl | _ :: _ => rfl

/-- The cons-cell case of `consListEquiv`. -/
private theorem consListEquiv_inl {S : Type*} (x : S) (l : List S) :
    consListEquiv S (Sum.inl (x, l)) = x :: l :=
  rfl

/-- The empty-list case of `consListEquiv`. -/
private theorem consListEquiv_inr {S : Type*} (u : Unit) :
    consListEquiv S (Sum.inr u) = [] := by
  cases u
  rfl

open scoped Matrix in
/-- The total weight of all paths from any stage is `1`. -/
private theorem pathWeight_total {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    ∑' l : List S, pathWeight U j l = 1 := by
  have hW : ∀ x, Summable (fun l : List S => pathWeight U x l) :=
    fun x => summable_pathWeight U hU0 hUsub hρ x
  have hrec : ∀ j, ∑' l : List S, pathWeight U j l
      = (1 - ∑ i, U i j) + ∑ x, U x j * (∑' l : List S, pathWeight U x l) := by
    intro j
    have htsum : (∑' l : List S, pathWeight U j l)
        = ∑' s : (S × List S) ⊕ Unit, pathWeight U j (consListEquiv S s) :=
      ((consListEquiv S).tsum_eq (fun l : List S => pathWeight U j l)).symm
    have h_inl : Summable ((fun s : (S × List S) ⊕ Unit =>
        pathWeight U j (consListEquiv S s)) ∘ Sum.inl) := by
      have hclean : Summable (fun p : S × List S => U p.1 j * pathWeight U p.1 p.2) := by
        have h := summable_prod_of_nonneg (f := fun p : S × List S =>
          U p.1 j * pathWeight U p.1 p.2)
          (fun p => mul_nonneg (hU0 p.1 j) (pathWeight_nonneg U hU0 hUsub p.1 p.2))
        apply h.mpr
        constructor
        · intro x
          exact (hW x).mul_left (U x j)
        · exact Summable.of_finite
      refine Summable.congr hclean (fun p => ?_)
      obtain ⟨x, l⟩ := p
      change U x j * pathWeight U x l =
        pathWeight U j (consListEquiv S (Sum.inl (x, l)))
      rw [consListEquiv_inl, pathWeight_cons]
    have h_inr : Summable ((fun s : (S × List S) ⊕ Unit =>
        pathWeight U j (consListEquiv S s)) ∘ Sum.inr) :=
      Summable.of_finite
    rw [htsum, Summable.tsum_sum h_inl h_inr]
    have hinr : (∑' u : Unit, (fun s : (S × List S) ⊕ Unit =>
        pathWeight U j (consListEquiv S s)) (Sum.inr u)) = 1 - ∑ i, U i j := by
      rw [tsum_fintype]
      simp only [consListEquiv_inr, pathWeight_nil]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
    have hinl : (∑' p : S × List S, (fun s : (S × List S) ⊕ Unit =>
        pathWeight U j (consListEquiv S s)) (Sum.inl p))
        = ∑ x, U x j * (∑' l : List S, pathWeight U x l) := by
      have hprod : Summable (fun p : S × List S => (fun s : (S × List S) ⊕ Unit =>
          pathWeight U j (consListEquiv S s)) (Sum.inl p)) :=
        Summable.congr h_inl (fun p => rfl)
      rw [Summable.tsum_prod hprod, tsum_fintype]
      apply Finset.sum_congr rfl
      intro x _
      have hper : ∀ l : List S, (fun s : (S × List S) ⊕ Unit =>
          pathWeight U j (consListEquiv S s)) (Sum.inl (x, l))
          = U x j * pathWeight U x l := by
        intro l
        change pathWeight U j (consListEquiv S (Sum.inl (x, l))) = _
        rw [consListEquiv_inl, pathWeight_cons]
      have hfun : (fun l : List S => (fun s : (S × List S) ⊕ Unit =>
          pathWeight U j (consListEquiv S s)) (Sum.inl (x, l)))
          = (fun l : List S => U x j * pathWeight U x l) := funext hper
      rw [hfun, tsum_mul_left]
    rw [hinl, hinr, add_comm]
  have hdet : IsUnit (1 - U).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ)
  have hcancel : ∀ v : S → ℝ, v ᵥ* (1 - U) = 0 → v = 0 := by
    intro v hv
    have h1 : (v ᵥ* (1 - U)) ᵥ* (1 - U)⁻¹ = (0 : S → ℝ) ᵥ* (1 - U)⁻¹ := by rw [hv]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h1
    exact h1
  have hWU : (fun j => ∑' l : List S, pathWeight U j l) ᵥ* (1 - U)
      = (fun j => 1 - ∑ i, U i j) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    funext j
    simp only [Pi.sub_apply, Matrix.vecMul_apply_eq_sum]
    have hcomm : (∑ x, (∑' l : List S, pathWeight U x l) * U x j)
        = ∑ x, U x j * (∑' l : List S, pathWeight U x l) :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcomm]
    have hr := hrec j
    linarith
  have h1U : (fun _ : S => (1 : ℝ)) ᵥ* (1 - U) = (fun j => 1 - ∑ i, U i j) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    funext j
    simp [Pi.sub_apply, Matrix.vecMul_apply_eq_sum]
  have hsub : ((fun j => ∑' l : List S, pathWeight U j l) - (fun _ : S => (1 : ℝ))) ᵥ* (1 - U)
      = 0 := by
    rw [Matrix.sub_vecMul, hWU, h1U, sub_self]
  have hcon := hcancel _ hsub
  have hpt := congrFun hcon j
  simp only [Pi.sub_apply, Pi.zero_apply] at hpt
  linarith

open scoped Matrix in
/-- The expected occupancy time in `i` from `j` is the fundamental matrix entry. -/
private theorem occ_eq_fundamentalMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (i j : S) :
    (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ))
      = fundamentalMatrix U i j := by
  have hE : ∀ x, Summable (fun l : List S =>
      pathWeight U x l * (occCount x l i : ℝ)) :=
    fun x => summable_occWeight U hU0 hUsub hρ i x
  have hW : ∀ x, Summable (fun l : List S => pathWeight U x l) :=
    fun x => summable_pathWeight U hU0 hUsub hρ x
  have hrec : ∀ j, (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ))
      = (1 : Matrix S S ℝ) i j
        + ∑ x, U x j * (∑' l : List S, pathWeight U x l * (occCount x l i : ℝ)) := by
    intro j
    have htsum : (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ))
        = ∑' s : (S × List S) ⊕ Unit, pathWeight U j (consListEquiv S s)
          * (occCount j (consListEquiv S s) i : ℝ) :=
      ((consListEquiv S).tsum_eq
        (fun l : List S => pathWeight U j l * (occCount j l i : ℝ))).symm
    have h_inl : Summable ((fun s : (S × List S) ⊕ Unit =>
        pathWeight U j (consListEquiv S s) * (occCount j (consListEquiv S s) i : ℝ))
        ∘ Sum.inl) := by
      have hclean : Summable (fun p : S × List S =>
          U p.1 j * ((if j = i then 1 else 0 : ℕ):ℝ) * pathWeight U p.1 p.2
          + U p.1 j * (pathWeight U p.1 p.2 * (occCount p.1 p.2 i : ℝ))) := by
        have h := summable_prod_of_nonneg (f := fun p : S × List S =>
          U p.1 j * ((if j = i then 1 else 0 : ℕ):ℝ) * pathWeight U p.1 p.2
          + U p.1 j * (pathWeight U p.1 p.2 * (occCount p.1 p.2 i : ℝ)))
          (fun p => add_nonneg
            (mul_nonneg (mul_nonneg (hU0 p.1 j) (Nat.cast_nonneg _))
              (pathWeight_nonneg U hU0 hUsub p.1 p.2))
            (mul_nonneg (hU0 p.1 j) (mul_nonneg
              (pathWeight_nonneg U hU0 hUsub p.1 p.2) (Nat.cast_nonneg _))))
        apply h.mpr
        constructor
        · intro x
          exact ((hW x).mul_left (U x j * ((if j = i then 1 else 0 : ℕ):ℝ))).add
            ((hE x).mul_left (U x j))
        · exact Summable.of_finite
      refine Summable.congr hclean (fun p => ?_)
      obtain ⟨x, l⟩ := p
      change U x j * ((if j = i then 1 else 0 : ℕ):ℝ) * pathWeight U x l
          + U x j * (pathWeight U x l * (occCount x l i : ℝ))
        = pathWeight U j (consListEquiv S (Sum.inl (x, l)))
          * (occCount j (consListEquiv S (Sum.inl (x, l))) i : ℝ)
      rw [consListEquiv_inl, pathWeight_cons, occCount_cons_add]
      push_cast
      ring
    have h_inr : Summable ((fun s : (S × List S) ⊕ Unit =>
        pathWeight U j (consListEquiv S s) * (occCount j (consListEquiv S s) i : ℝ))
        ∘ Sum.inr) :=
      Summable.of_finite
    rw [htsum, Summable.tsum_sum h_inl h_inr]
    have hinr : (∑' u : Unit, (fun s : (S × List S) ⊕ Unit =>
        pathWeight U j (consListEquiv S s) * (occCount j (consListEquiv S s) i : ℝ))
        (Sum.inr u))
        = (1 - ∑ i, U i j) * ((if j = i then 1 else 0 : ℕ):ℝ) := by
      rw [tsum_fintype]
      simp only [consListEquiv_inr, pathWeight_nil, occCount_nil]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
    have hinl : (∑' p : S × List S, (fun s : (S × List S) ⊕ Unit =>
        pathWeight U j (consListEquiv S s) * (occCount j (consListEquiv S s) i : ℝ))
        (Sum.inl p))
        = ∑ x, (U x j * ((if j = i then 1 else 0 : ℕ):ℝ) * (∑' l, pathWeight U x l)
          + U x j * (∑' l, pathWeight U x l * (occCount x l i : ℝ))) := by
      have hprod : Summable (fun p : S × List S => (fun s : (S × List S) ⊕ Unit =>
          pathWeight U j (consListEquiv S s) * (occCount j (consListEquiv S s) i : ℝ))
          (Sum.inl p)) :=
        Summable.congr h_inl (fun p => rfl)
      rw [Summable.tsum_prod hprod, tsum_fintype]
      apply Finset.sum_congr rfl
      intro x _
      have hper : ∀ l' : List S, (fun s : (S × List S) ⊕ Unit =>
          pathWeight U j (consListEquiv S s) * (occCount j (consListEquiv S s) i : ℝ))
          (Sum.inl (x, l'))
          = U x j * ((if j = i then 1 else 0 : ℕ):ℝ) * pathWeight U x l'
            + U x j * (pathWeight U x l' * (occCount x l' i : ℝ)) := by
        intro l'
        change pathWeight U j (consListEquiv S (Sum.inl (x, l')))
            * (occCount j (consListEquiv S (Sum.inl (x, l'))) i : ℝ) = _
        rw [consListEquiv_inl, pathWeight_cons, occCount_cons_add]
        push_cast
        ring
      have hfun : (fun l' : List S => (fun s : (S × List S) ⊕ Unit =>
          pathWeight U j (consListEquiv S s) * (occCount j (consListEquiv S s) i : ℝ))
          (Sum.inl (x, l')))
          = (fun l' : List S => U x j * ((if j = i then 1 else 0 : ℕ):ℝ)
            * pathWeight U x l'
            + U x j * (pathWeight U x l' * (occCount x l' i : ℝ))) := funext hper
      have hs1 : Summable (fun l' : List S =>
          U x j * ((if j = i then 1 else 0 : ℕ):ℝ) * pathWeight U x l') :=
        (hW x).mul_left _
      have hs2 : Summable (fun l' : List S =>
          U x j * (pathWeight U x l' * (occCount x l' i : ℝ))) :=
        (hE x).mul_left _
      rw [hfun, Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_mul_left]
    rw [hinl, hinr]
    have hW1 : ∀ x, (∑' l : List S, pathWeight U x l) = 1 :=
      fun x => pathWeight_total U hU0 hUsub hρ x
    simp only [hW1]
    rw [Finset.sum_add_distrib]
    have hfac : (∑ x, U x j * ((if j = i then 1 else 0 : ℕ):ℝ) * 1)
        = ((if j = i then 1 else 0 : ℕ):ℝ) * (∑ x, U x j) := by
      simp only [mul_one]
      rw [← Finset.sum_mul, mul_comm]
    rw [hfac]
    have hδ : (((if j = i then 1 else 0 : ℕ)):ℝ) = (1 : Matrix S S ℝ) i j := by
      by_cases h : j = i
      · subst h
        simp
      · have h' : i ≠ j := fun e => h e.symm
        simp [h, h']
    have hkey : ((if j = i then 1 else 0 : ℕ):ℝ) * (∑ x, U x j)
        + (1 - ∑ i, U i j) * ((if j = i then 1 else 0 : ℕ):ℝ)
        = ((if j = i then 1 else 0 : ℕ):ℝ) := by
      have hS : (∑ x, U x j) + (1 - ∑ i, U i j) = 1 := by ring
      calc ((if j = i then 1 else 0 : ℕ):ℝ) * (∑ x, U x j)
            + (1 - ∑ i, U i j) * ((if j = i then 1 else 0 : ℕ):ℝ)
          = ((if j = i then 1 else 0 : ℕ):ℝ) * ((∑ x, U x j) + (1 - ∑ i, U i j)) := by ring
        _ = ((if j = i then 1 else 0 : ℕ):ℝ) * 1 := by rw [hS]
        _ = ((if j = i then 1 else 0 : ℕ):ℝ) := mul_one _
    linarith [hkey, hδ]
  have hdet : IsUnit (1 - U).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ)
  have hcancel : ∀ v : S → ℝ, v ᵥ* (1 - U) = 0 → v = 0 := by
    intro v hv
    have h1 : (v ᵥ* (1 - U)) ᵥ* (1 - U)⁻¹ = (0 : S → ℝ) ᵥ* (1 - U)⁻¹ := by rw [hv]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h1
    exact h1
  have hEU : (fun j => ∑' l : List S, pathWeight U j l * (occCount j l i : ℝ)) ᵥ* (1 - U)
      = (fun j => (1 : Matrix S S ℝ) i j) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    funext j
    simp only [Pi.sub_apply, Matrix.vecMul_apply_eq_sum]
    have hcomm : (∑ x, (∑' l : List S, pathWeight U x l * (occCount x l i : ℝ)) * U x j)
        = ∑ x, U x j * (∑' l : List S, pathWeight U x l * (occCount x l i : ℝ)) :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcomm]
    have hr := hrec j
    linarith
  have hNU : (fun j => fundamentalMatrix U i j) ᵥ* (1 - U)
      = (fun j => (1 : Matrix S S ℝ) i j) := by
    funext j
    simp only [Matrix.vecMul_apply_eq_sum]
    have h1 : (∑ k, fundamentalMatrix U i k * (1 - U) k j)
        = (1 : Matrix S S ℝ) i j := by
      have h2 : ((1 - U)⁻¹ * (1 - U)) i j = (1 : Matrix S S ℝ) i j := by
        rw [Matrix.nonsing_inv_mul _ hdet]
      rw [Matrix.mul_apply] at h2
      exact h2
    exact h1
  have hsub : ((fun j => ∑' l : List S, pathWeight U j l * (occCount j l i : ℝ))
      - (fun j => fundamentalMatrix U i j)) ᵥ* (1 - U) = 0 := by
    rw [Matrix.sub_vecMul, hEU, hNU, sub_self]
  have hcon := hcancel _ hsub
  have hpt := congrFun hcon j
  simp only [Pi.sub_apply, Pi.zero_apply] at hpt
  linarith

/-- **Occupancy times from the fundamental matrix.** Let `U` be the transient matrix of a life
cycle with finitely many living stages `S`: entries nonnegative with column sums at most `1` (the
death probabilities `1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each
path `l` from stage `j` by `pathWeight U j l`. Then the fundamental matrix `N = (1 - U)⁻¹` has as
its entry `N i j` the expected number of time steps that an individual starting in stage `j` spends
in stage `i`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (4), doi:10.1111/1365-2656.12752, crediting H. Caswell (2001,
2006, 2009). -/
public theorem fundamentalMatrix_occupancy_mean {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ i j, (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ)) = fundamentalMatrix U i j
    := by
  intro i j
  exact occ_eq_fundamentalMatrix U hU0 hUsub hρ i j

end WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted
