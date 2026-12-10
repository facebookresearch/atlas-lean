/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Continuous
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff

/-!
# Soundness and completeness of loopless flux constraints

`WantedExt.Biology.LooplessFluxWanted.ContainsLoop` says an internal flux contains a loop.
Absence of a loop is equivalent to a metabolite-potential certificate and to a
reaction-energy certificate annihilated by a kernel-spanning matrix. The main result is
`WantedExt.Biology.LooplessFluxWanted.not_containsLoop_iff_certificates`, proved from a
private Gordan alternative over the support-signed submatrix (via strict separation of the
image of the simplex), a bridge between full and support sums, and sign-pattern lemmas.

Source: E. Noor, N. E. Lewis, R. Milo, "A proof for loop-law constraints in stoichiometric
metabolic networks", BMC Systems Biology 6 (2012), 140, Corollaries 2–3 and equations (1)–(2),
https://doi.org/10.1186/1752-0509-6-140.
-/

@[expose] public section

namespace WantedExt.Biology.LooplessFluxWanted

open Matrix

/-- An internal flux `v` contains a loop: `∃ x ≠ 0, A x = 0` with `sign xᵢ ∈ {sign vᵢ, 0}` for
every `i`, so that some nonzero kernel vector of the internal stoichiometric matrix `A` uses only
active reactions, in their active directions (Noor, Lewis and Milo 2012). -/
def ContainsLoop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 ∧
    ∀ i, Real.sign (x i) = Real.sign (v i) ∨ Real.sign (x i) = 0

/-- Membership of `Real.sign t` in `{s, 0}` for `s = ±1` is nonnegativity of `s * t`. -/
private theorem sign_mem_iff {s t : ℝ} (hs : s = -1 ∨ s = 1) :
    (Real.sign t = s ∨ Real.sign t = 0) ↔ 0 ≤ s * t := by
  rcases hs with rfl | rfl
  · constructor
    · rintro (h | h)
      · have ht : t ≤ 0 := by
          by_contra hcon
          push Not at hcon
          rw [Real.sign_of_pos hcon] at h
          linarith
        calc (0 : ℝ) ≤ -t := neg_nonneg.mpr ht
          _ = -1 * t := by ring
      · rw [Real.sign_eq_zero_iff] at h
        subst h
        simp
    · intro h
      have ht : t ≤ 0 := by
        have h2 : (-1 : ℝ) * t = -t := by ring
        rw [h2] at h
        exact neg_nonneg.mp h
      rcases eq_or_lt_of_le ht with heq | hlt
      · right
        rw [heq]
        exact Real.sign_zero
      · left
        exact Real.sign_of_neg hlt
  · constructor
    · rintro (h | h)
      · have ht : 0 ≤ t := by
          by_contra hcon
          push Not at hcon
          rw [Real.sign_of_neg hcon] at h
          linarith
        simpa using ht
      · rw [Real.sign_eq_zero_iff] at h
        subst h
        simp
    · intro h
      have ht : 0 ≤ t := by simpa using h
      rcases eq_or_lt_of_le ht with heq | hlt
      · right
        rw [← heq]
        exact Real.sign_zero
      · left
        exact Real.sign_of_pos hlt

/-- For `s = ±1`, `Real.sign t = -s` is strict negativity of `s * t`. -/
private theorem sign_eq_neg_iff {s t : ℝ} (hs : s = -1 ∨ s = 1) :
    Real.sign t = -s ↔ s * t < 0 := by
  rcases hs with rfl | rfl
  · constructor
    · intro h
      have ht : 0 < t := by
        by_contra hcon
        push Not at hcon
        rcases eq_or_lt_of_le hcon with heq | hlt
        · subst heq
          rw [Real.sign_zero, neg_neg] at h
          linarith
        · rw [Real.sign_of_neg hlt, neg_neg] at h
          linarith
      calc (-1 : ℝ) * t = -t := by ring
        _ < 0 := neg_lt_zero.mpr ht
    · intro h
      have ht : 0 < t := by
        have h2 : (-1 : ℝ) * t = -t := by ring
        rw [h2] at h
        exact neg_lt_zero.mp h
      rw [Real.sign_of_pos ht, neg_neg]
  · constructor
    · intro h
      have ht : t < 0 := by
        by_contra hcon
        push Not at hcon
        rcases eq_or_lt_of_le hcon with heq | hlt
        · subst heq
          rw [Real.sign_zero] at h
          linarith
        · rw [Real.sign_of_pos hlt] at h
          linarith
      simpa using ht
    · intro h
      have ht : t < 0 := by simpa using h
      rw [Real.sign_of_neg ht]

/-- For `s = ±1`, strict positivity of `s * t` determines `Real.sign t`. -/
private theorem sign_eq_of_pos_mul {s t : ℝ} (hs : s = -1 ∨ s = 1) (h : 0 < s * t) :
    Real.sign t = s := by
  rcases hs with rfl | rfl
  · have ht : t < 0 := by
      have h2 : (-1 : ℝ) * t = -t := by ring
      rw [h2] at h
      exact neg_pos.mp h
    exact Real.sign_of_neg ht
  · have ht : 0 < t := by simpa using h
    exact Real.sign_of_pos ht

/-- The square of `±1` is `1`. -/
private theorem sq_eq_one_of_mem {s : ℝ} (hs : s = -1 ∨ s = 1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> ring

/-- Neither `1` nor `-1` is zero. -/
private theorem ne_zero_of_mem {s : ℝ} (hs : s = -1 ∨ s = 1) : s ≠ 0 := by
  rintro rfl
  rcases hs with h | h <;> linarith

/-- Multiplying two `s`-signed values cancels the signs when `s * s = 1`. -/
private theorem mul_of_mul_mul {s a b : ℝ} (hss : s * s = 1) :
    (s * a) * (s * b) = a * b := by
  calc (s * a) * (s * b) = (s * s) * (a * b) := by ring
    _ = a * b := by rw [hss, one_mul]

/-- The support-signed submatrix: column `j` of `A` scaled by `sign (v j)`. -/
private noncomputable def signedMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : Matrix (Fin m) {i : Fin n // v i ≠ 0} ℝ :=
  fun l j => Real.sign (v j) * A l j

open scoped Classical in
/-- A sum over all reactions of a function vanishing off the support equals the support sum. -/
private theorem sum_over_support {n : ℕ} (v : Fin n → ℝ) (F : Fin n → ℝ)
    (hF : ∀ i, v i = 0 → F i = 0) :
    ∑ i, F i = ∑ j : {i : Fin n // v i ≠ 0}, F j := by
  have hbridge : ∀ G : Fin n → ℝ,
      (∑ i, (if v i ≠ 0 then G i else 0)) = ∑ j : {i : Fin n // v i ≠ 0}, G j := by
    intro G
    rw [← Finset.sum_filter (fun i => v i ≠ 0) G]
    rw [← Finset.sum_subtype_eq_sum_filter G]
    rw [Finset.subtype_univ]
  rw [← hbridge]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : v i ≠ 0
  · simp [hi]
  · simp [hi, hF i (not_not.mp hi)]

open scoped Classical in
/-- **Gordan's theorem of the alternative.** If no nonzero nonnegative vector lies in the
kernel of `B`, some `y` makes every coordinate of `Bᵀ y` strictly positive. -/
private theorem gordan {m : ℕ} {ι : Type*} [Fintype ι]
    (B : Matrix (Fin m) ι ℝ)
    (hB : ¬∃ w : ι → ℝ, w ≠ 0 ∧ (∀ j, 0 ≤ w j) ∧ B *ᵥ w = 0) :
    ∃ y : Fin m → ℝ, ∀ j, 0 < (Bᵀ *ᵥ y) j := by
  classical
  set Δ : Set (ι → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} with hΔ
  set K : Set (Fin m → ℝ) := (fun w => B *ᵥ w) '' Δ with hK
  have hΔconvex : Convex ℝ Δ := by
    intro x hx y hy a b ha hb hab
    have hx' : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 := hx
    have hy' : (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 := hy
    have hmem : (∀ j, 0 ≤ (a • x + b • y) j) ∧ ∑ j, (a • x + b • y) j = 1 := by
      refine ⟨fun j => ?_, ?_⟩
      · have hxj := hx'.1 j
        have hyj := hy'.1 j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha hxj) (mul_nonneg hb hyj)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx'.2, hy'.2,
          mul_one, mul_one, hab]
    exact hmem
  have hΔclosed : IsClosed Δ := by
    have h1 : IsClosed {w : ι → ℝ | ∀ j, 0 ≤ w j} := by
      have heq : {w : ι → ℝ | ∀ j, 0 ≤ w j} = ⋂ j, {w : ι → ℝ | (0 : ℝ) ≤ w j} := by
        ext w
        simp
      rw [heq]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {w : ι → ℝ | ∑ j, w j = 1} :=
      isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
    have heq : Δ = {w : ι → ℝ | ∀ j, 0 ≤ w j} ∩ {w : ι → ℝ | ∑ j, w j = 1} := by
      rw [hΔ]
      ext w
      simp
    rw [heq]
    exact h1.inter h2
  have hΔcompact : IsCompact Δ := by
    refine IsCompact.of_isClosed_subset (s := Set.Icc 0 1) ?_ hΔclosed ?_
    · have heq : (Set.Icc (0 : ι → ℝ) 1) = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
        ext w
        simp [Set.mem_Icc, Pi.le_def]
      rw [heq]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    · intro w hw
      have hw' : (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 := hw
      simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
      refine ⟨hw'.1, fun j => ?_⟩
      calc w j ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw'.1 j) (Finset.mem_univ j)
        _ = 1 := hw'.2
  have hcont : Continuous fun w : ι → ℝ => B *ᵥ w :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hKconvex : Convex ℝ K := hΔconvex.linear_image B.mulVecLin
  have hKcompact : IsCompact K := hΔcompact.image hcont
  have hKclosed : IsClosed K := hKcompact.isClosed
  by_cases h0 : (0 : Fin m → ℝ) ∈ K
  · obtain ⟨w, hwΔ, hBw⟩ : ∃ w, w ∈ Δ ∧ B *ᵥ w = 0 := h0
    have hw' : (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 := hwΔ
    refine absurd ⟨w, ?_, hw'.1, hBw⟩ hB
    intro hw0
    rw [hw0] at hw'
    simp at hw'
  · obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed hKconvex hKclosed h0
    have hfu' : (0 : ℝ) < u := by
      have h := hfu
      rwa [map_zero] at h
    have hdecomp : ∀ z : Fin m → ℝ, z = ∑ l, Pi.single l (z l) := by
      intro z
      ext l'
      simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
    have happly : ∀ z : Fin m → ℝ, f z = ∑ l, z l * f (Pi.single l 1) := by
      intro z
      conv_lhs => rw [hdecomp z]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro l _
      have h1 : z l • (1 : ℝ) = z l := by simp [smul_eq_mul]
      have h2 : Pi.single l (z l) = z l • Pi.single l (1 : ℝ) := by
        conv_lhs => rw [← h1]
        exact Pi.single_smul' l (z l) 1
      rw [h2, map_smul, smul_eq_mul]
    have hcol : ∀ (j : ι) (l : Fin m), (B *ᵥ (Pi.single j 1)) l = B l j := by
      intro j l
      have hterm : ∀ j' : ι, j' ≠ j → B l j' * (Pi.single j 1 : ι → ℝ) j' = 0 := by
        intro j' hj'
        rw [Pi.single_eq_of_ne hj' 1, mul_zero]
      rw [Matrix.mulVec_apply_eq_sum,
        Finset.sum_eq_single j (fun j' _ hj' => hterm j' hj')
          (fun hj => absurd (Finset.mem_univ j) hj),
        Pi.single_eq_same, mul_one]
    have hsingle_mem : ∀ j : ι, Pi.single j 1 ∈ Δ := by
      intro j
      have hmem : (∀ j', 0 ≤ (Pi.single j 1 : ι → ℝ) j') ∧
          ∑ j', (Pi.single j 1 : ι → ℝ) j' = 1 := by
        refine ⟨fun j' => ?_, ?_⟩
        · by_cases hjj : j = j'
          · subst hjj
            rw [Pi.single_eq_same]
            exact zero_le_one
          · rw [Pi.single_eq_of_ne (Ne.symm hjj) 1]
        · rw [Finset.sum_eq_single j (fun j' _ hj' => Pi.single_eq_of_ne hj' 1)
            (fun hj => absurd (Finset.mem_univ j) hj),
            Pi.single_eq_same]
      exact hmem
    refine ⟨fun l => f (Pi.single l 1), fun j => ?_⟩
    have hmemK : B *ᵥ (Pi.single j 1) ∈ K := by
      simp only [hK, Set.mem_image]
      exact ⟨Pi.single j 1, hsingle_mem j, rfl⟩
    have hlt := hfK _ hmemK
    have hEq : (Bᵀ *ᵥ (fun l => f (Pi.single l 1))) j = f (B *ᵥ (Pi.single j 1)) := by
      rw [Matrix.mulVec_apply_eq_sum, happly]
      apply Finset.sum_congr rfl
      intro l _
      rw [Matrix.transpose_apply, hcol]
    rw [hEq]
    exact lt_trans hfu' hlt

open scoped Classical in
/-- A nonnegative kernel vector of the support-signed submatrix yields a contained loop. -/
private theorem loop_of_gordan_w {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (w : {i : Fin n // v i ≠ 0} → ℝ) (hw0 : w ≠ 0)
    (hwpos : ∀ j, 0 ≤ w j) (hwker : signedMatrix A v *ᵥ w = 0) :
    ContainsLoop A v := by
  refine ⟨fun i => if h : v i ≠ 0 then Real.sign (v i) * w ⟨i, h⟩ else 0, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    have hj0 : w j ≠ 0 := by simpa using hj
    intro hx
    apply hj0
    have hxj := congrFun hx (↑j)
    rw [dite_eq_left j.2] at hxj
    simp only [Pi.zero_apply] at hxj
    have hσ := Real.sign_apply_eq_of_ne_zero (v ↑j) j.2
    have hσ0 := ne_zero_of_mem hσ
    have heta : ((⟨↑j, j.2⟩ : {i : Fin n // v i ≠ 0})) = j := rfl
    rw [heta] at hxj
    exact (mul_eq_zero.mp hxj).resolve_left hσ0
  · have hAx : A *ᵥ (fun i => if h : v i ≠ 0 then Real.sign (v i) * w ⟨i, h⟩ else 0)
        = signedMatrix A v *ᵥ w := by
      ext l
      simp only [Matrix.mulVec_apply_eq_sum]
      rw [sum_over_support v
        (fun i => A l i * (if h : v i ≠ 0 then Real.sign (v i) * w ⟨i, h⟩ else 0)) ?hvanish]
      · apply Finset.sum_congr rfl
        intro j _
        rw [dite_eq_left j.2]
        have heta : ((⟨↑j, j.2⟩ : {i : Fin n // v i ≠ 0})) = j := rfl
        rw [heta]
        simp only [signedMatrix]
        ring
      · intro i hi
        simp only [dite_eq_right (fun h : v i ≠ 0 => h hi), mul_zero]
    rw [hAx, hwker]
  · intro i
    by_cases hi : v i ≠ 0
    · have hσ := Real.sign_apply_eq_of_ne_zero (v i) hi
      rw [sign_mem_iff hσ]
      have hxi : ((fun i => if h : v i ≠ 0 then Real.sign (v i) * w ⟨i, h⟩ else 0) i)
          = Real.sign (v i) * w ⟨i, hi⟩ := dite_eq_left hi
      rw [hxi]
      have hss := sq_eq_one_of_mem hσ
      have hpos := hwpos ⟨i, hi⟩
      calc (0 : ℝ) ≤ w ⟨i, hi⟩ := hpos
        _ = Real.sign (v i) * (Real.sign (v i) * w ⟨i, hi⟩) := by
            rw [← mul_assoc, hss, one_mul]
    · right
      have hxi : ((fun i => if h : v i ≠ 0 then Real.sign (v i) * w ⟨i, h⟩ else 0) i)
          = 0 := dite_eq_right hi
      rw [hxi, Real.sign_zero]

open scoped Classical in
/-- Absence of a loop yields a metabolite-potential certificate, via Gordan's alternative over
the support-signed submatrix. -/
private theorem cert_of_not_containsLoop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (hLoop : ¬ContainsLoop A v) :
    ∃ y : Fin m → ℝ, ∀ i, v i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = -Real.sign (v i) := by
  have hB : ¬∃ w : {i : Fin n // v i ≠ 0} → ℝ,
      w ≠ 0 ∧ (∀ j, 0 ≤ w j) ∧ signedMatrix A v *ᵥ w = 0 := by
    rintro ⟨w, hw0, hwpos, hwker⟩
    exact hLoop (loop_of_gordan_w A v w hw0 hwpos hwker)
  obtain ⟨y, hy⟩ := gordan (signedMatrix A v) hB
  refine ⟨-y, fun i hi => ?_⟩
  have hσ := Real.sign_apply_eq_of_ne_zero (v i) hi
  have hBcomp : ∀ j : {i : Fin n // v i ≠ 0},
      ((signedMatrix A v)ᵀ *ᵥ y) j = Real.sign (v j) * (Aᵀ *ᵥ y) j := by
    intro j
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, signedMatrix]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hpos : 0 < Real.sign (v i) * (Aᵀ *ᵥ y) i := by
    have h := hy ⟨i, hi⟩
    rw [hBcomp] at h
    exact h
  have hsignEq : Real.sign ((Aᵀ *ᵥ y) i) = Real.sign (v i) :=
    sign_eq_of_pos_mul hσ hpos
  have hneg : Aᵀ *ᵥ (-y) = -(Aᵀ *ᵥ y) := map_neg Aᵀ.mulVecLin y
  rw [hneg, Pi.neg_apply, Real.sign_neg, hsignEq]

open scoped Classical in
/-- A metabolite-potential certificate yields a reaction-energy certificate annihilated by `N`. -/
private theorem energy_of_potential {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (N : Matrix (Fin k) (Fin n) ℝ)
    (hN : Submodule.span ℝ (Set.range N) = LinearMap.ker A.mulVecLin)
    (y : Fin m → ℝ) (hy : ∀ i, v i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = -Real.sign (v i)) :
    ∃ G : Fin n → ℝ, N *ᵥ G = 0 ∧
      ∀ i, v i ≠ 0 → Real.sign (G i) = -Real.sign (v i) := by
  refine ⟨Aᵀ *ᵥ y, ?_, fun i hi => hy i hi⟩
  have hrow : ∀ j : Fin k, A *ᵥ (N j) = 0 := by
    intro j
    have hmem : N j ∈ Submodule.span ℝ (Set.range N) := Submodule.subset_span ⟨j, rfl⟩
    rw [hN, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    exact hmem
  ext j
  simp only [Pi.zero_apply]
  rw [Matrix.mulVec_apply_eq_sum]
  have hrow0 : ∀ l : Fin m, (∑ i, A l i * N j i) = 0 := fun l => by
    have hlj := congrFun (hrow j) l
    simpa [Matrix.mulVec_apply_eq_sum] using hlj
  calc ∑ i, N j i * (Aᵀ *ᵥ y) i = ∑ i, ∑ l, (A l i * N j i) * y l := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [Matrix.transpose_apply]
        ring
    _ = ∑ l, ∑ i, (A l i * N j i) * y l := Finset.sum_comm
    _ = ∑ l, (∑ i, A l i * N j i) * y l := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_mul]
    _ = 0 := by simp [hrow0]

open scoped Classical in
/-- A reaction-energy certificate precludes any contained loop. -/
private theorem not_loop_of_energy {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (N : Matrix (Fin k) (Fin n) ℝ)
    (hN : Submodule.span ℝ (Set.range N) = LinearMap.ker A.mulVecLin)
    (G : Fin n → ℝ) (hNG : N *ᵥ G = 0)
    (hG : ∀ i, v i ≠ 0 → Real.sign (G i) = -Real.sign (v i)) :
    ¬ContainsLoop A v := by
  rintro ⟨x, hx0, hAx, hsign⟩
  have hxvanish : ∀ i, v i = 0 → x i = 0 := by
    intro i hi0
    have h := hsign i
    rw [hi0, Real.sign_zero] at h
    rcases h with h | h <;> exact Real.sign_eq_zero_iff.mp h
  have hxspan : x ∈ Submodule.span ℝ (Set.range N) := by
    rw [hN, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hAx
  have hdot0 : x ⬝ᵥ G = 0 := by
    refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ G = 0) ?mem ?zero ?add ?smul hxspan
    · intro z hz
      obtain ⟨j, rfl⟩ := hz
      have hNj : N j ⬝ᵥ G = (N *ᵥ G) j := by
        calc N j ⬝ᵥ G = ∑ i, N j i * G i := rfl
          _ = (N *ᵥ G) j := (Matrix.mulVec_apply_eq_sum _ _ _).symm
      rw [hNj]
      have h := congrFun hNG j
      simpa using h
    · exact zero_dotProduct G
    · intro z1 z2 _ _ ih1 ih2
      rw [add_dotProduct, ih1, ih2, add_zero]
    · intro a z _ ih
      rw [smul_dotProduct, ih, smul_zero]
  have hterm : ∀ i : Fin n, x i * G i ≤ 0 ∧ (x i ≠ 0 → x i * G i < 0) := by
    intro i
    by_cases hi : v i ≠ 0
    · have hσ := Real.sign_apply_eq_of_ne_zero (v i) hi
      have hss := sq_eq_one_of_mem hσ
      have hsx : 0 ≤ Real.sign (v i) * x i := (sign_mem_iff hσ).mp (hsign i)
      have hsG : Real.sign (v i) * G i < 0 := (sign_eq_neg_iff hσ).mp (hG i hi)
      have hfactor : x i * G i = (Real.sign (v i) * x i) * (Real.sign (v i) * G i) :=
        (mul_of_mul_mul hss).symm
      refine ⟨?_, ?_⟩
      · rw [hfactor]
        exact mul_nonpos_of_nonneg_of_nonpos hsx (le_of_lt hsG)
      · intro hxi
        rw [hfactor]
        apply mul_neg_of_pos_of_neg
        · have hne : Real.sign (v i) * x i ≠ 0 :=
            mul_ne_zero (ne_zero_of_mem hσ) hxi
          exact lt_of_le_of_ne hsx (Ne.symm hne)
        · exact hsG
    · have hi0 : v i = 0 := not_not.mp hi
      have hxi0 : x i = 0 := hxvanish i hi0
      simp [hxi0]
  have hsum_neg : ∑ i, x i * G i < 0 := by
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hx0
    have hi0' : x i0 ≠ 0 := by simpa using hi0
    have hneg0 := (hterm i0).2 hi0'
    have h := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
      (f := fun i => -(x i * G i)) (fun i _ => neg_nonneg.mpr (hterm i).1)).mpr
      ⟨i0, Finset.mem_univ i0, neg_pos.mpr hneg0⟩
    rw [Finset.sum_neg_distrib] at h
    exact neg_pos.mp h
  have hdotEq : x ⬝ᵥ G = ∑ i, x i * G i := rfl
  rw [hdotEq] at hdot0
  exact (ne_of_lt hsum_neg) hdot0

/-- **Soundness and completeness of loopless constraints.** For every real internal
stoichiometric matrix `A` and internal flux `v`, absence of a contained loop is equivalent
both to a metabolite-potential certificate and to a reaction-energy certificate annihilated
by `N`, whose rows span the entire kernel of `A`. Each certificate has sign opposite to the
flux on active reactions; inactive reactions impose no sign condition. No steady-state or
nonzero-flux hypothesis is required. All dimensions are finite and may be zero, and the
spanning rows of `N` need not be independent.

Source: E. Noor, N. E. Lewis, R. Milo, "A proof for loop-law constraints in stoichiometric
metabolic networks", BMC Systems Biology 6 (2012), 140, Corollaries 2–3 and equations (1)–(2),
https://doi.org/10.1186/1752-0509-6-140. -/
public theorem not_containsLoop_iff_certificates {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (N : Matrix (Fin k) (Fin n) ℝ)
    (hN : Submodule.span ℝ (Set.range N) = LinearMap.ker A.mulVecLin) :
    (¬ ContainsLoop A v ↔
      ∃ y : Fin m → ℝ, ∀ i, v i ≠ 0 →
        Real.sign ((Aᵀ *ᵥ y) i) = -Real.sign (v i)) ∧
    (¬ ContainsLoop A v ↔
      ∃ G : Fin n → ℝ, N *ᵥ G = 0 ∧
        ∀ i, v i ≠ 0 → Real.sign (G i) = -Real.sign (v i)) := by
  have h12 := cert_of_not_containsLoop A v
  have h23 : (∃ y : Fin m → ℝ, ∀ i, v i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = -Real.sign (v i)) →
      (∃ G : Fin n → ℝ, N *ᵥ G = 0 ∧
        ∀ i, v i ≠ 0 → Real.sign (G i) = -Real.sign (v i)) := by
    rintro ⟨y, hy⟩
    exact energy_of_potential A v N hN y hy
  have h31 : (∃ G : Fin n → ℝ, N *ᵥ G = 0 ∧
        ∀ i, v i ≠ 0 → Real.sign (G i) = -Real.sign (v i)) →
      ¬ContainsLoop A v := by
    rintro ⟨G, hNG, hG⟩
    exact not_loop_of_energy A v N hN G hNG hG
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨fun h => h23 (h12 h), h31⟩⟩

end WantedExt.Biology.LooplessFluxWanted
