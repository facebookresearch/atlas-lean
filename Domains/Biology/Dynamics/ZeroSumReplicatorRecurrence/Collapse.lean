/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorStability
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.InformationTheory.LogSum

/-!
# Boundary collapse of zero-sum replicator dynamics without an interior equilibrium

For an antisymmetric matrix game `A` (a symmetric zero-sum game), Tucker's strict
complementarity gives a Nash equilibrium `z` such that every strategy is either played by `z` or
earns strictly less than `0` against it. If `A` has no interior Nash equilibrium, the relative
entropy of `z` with respect to an interior solution of the replicator equation strictly
decreases, and every strategy outside the support of a Nash equilibrium of maximal support dies
out.

## Main results

* `Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.exists_isNash_strictComplementarity`:
  Tucker's strict complementarity for antisymmetric matrix games.
* `hasDerivAt_relEntropy_of_strictComplementarity`: the corrected strict decrease of the relative
  entropy.
* `Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.tendsto_zero_of_isNash_maximal`:
  boundary collapse.

## References

* V. Boone and G. Piliouras, *From Darwin to Poincaré and von Neumann: recurrence and cycles in
  evolutionary and algorithmic game theory*, arXiv:1910.01334 (2019), Section 5 (Lemma 3 and
  Theorem 6).
-/

@[expose] public section

open Set Filter Matrix Topology
open MathlibExt.Biology.Dynamics.Replicator

namespace Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- For an antisymmetric matrix, `u · A v = -(v · A u)`. -/
theorem dotProduct_mulVec_swap (hA : ∀ i j, A i j = -A j i) (u v : Fin n → ℝ) :
    u ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ u) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA j i]
  ring

/-- For an antisymmetric matrix, `u · A u = 0`. -/
theorem dotProduct_mulVec_self (hA : ∀ i j, A i j = -A j i) (u : Fin n → ℝ) :
    u ⬝ᵥ A *ᵥ u = 0 := by
  have h := dotProduct_mulVec_swap hA u u
  linarith

/-- A Nash equilibrium `p` of an antisymmetric matrix game gives every strategy a payoff of at
most `0`: `(A p)_j ≤ 0`. -/
theorem IsNash.mulVec_nonpos (hA : ∀ i j, A i j = -A j i) {p : Fin n → ℝ} (hp : IsNash A p)
    (j : Fin n) : (A *ᵥ p) j ≤ 0 := by
  have h := hp.2 (Pi.single j 1) ⟨fun i => by
    by_cases hij : i = j <;> simp [hij], by simp⟩
  rwa [single_one_dotProduct, dotProduct_mulVec_self hA] at h

private theorem exists_strict_at (hA : ∀ i j, A i j = -A j i) (k : Fin n) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ j, (A *ᵥ x) j ≤ 0) ∧ 1 ≤ x k - (A *ᵥ x) k := by
  classical
  let M : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of fun r j =>
    Fin.lastCases (A k j - (Pi.single k (1 : ℝ) : Fin n → ℝ) j) (fun i => A i j) r
  let b : Fin (n + 1) → ℝ := Fin.lastCases (-1) fun _ => 0
  have hfeas : ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ r, (M *ᵥ x) r ≤ b r := by
    refine (Matrix.exists_nonneg_mulVec_le_iff M b).2 fun y hy hMy => ?_
    set w : Fin n → ℝ := fun i => y (Fin.castSucc i)
    set lam := y (Fin.last n)
    have hb : b ⬝ᵥ y = -lam := by
      simp [b, dotProduct, Fin.sum_univ_castSucc, lam]
    rw [hb, neg_nonneg]
    by_contra hlam
    push Not at hlam
    set u : Fin n → ℝ := w + lam • (Pi.single k (1 : ℝ) : Fin n → ℝ)
    have hcol : ∀ j, (Mᵀ *ᵥ y) j =
        ∑ i, A i j * w i + (A k j - (Pi.single k (1 : ℝ) : Fin n → ℝ) j) * lam := by
      intro j
      simp [M, mulVec, dotProduct, Fin.sum_univ_castSucc, w, lam, transpose_apply, mul_comm]
    have hAu : ∀ j, (A *ᵥ u) j = -(Mᵀ *ᵥ y) j - lam * (Pi.single k (1 : ℝ) : Fin n → ℝ) j := by
      intro j
      rw [hcol j]
      simp only [u, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (A *ᵥ w) j = -∑ i, A i j * w i := by
        simp only [mulVec, dotProduct, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hA j i]; ring
      have h2 : (A *ᵥ (Pi.single k (1 : ℝ) : Fin n → ℝ)) j = -A k j := by
        rw [mulVec_single_one]
        exact hA j k
      rw [h1, h2]
      ring
    have hsing : ∀ j, 0 ≤ (Pi.single k (1 : ℝ) : Fin n → ℝ) j := fun j => by
      by_cases hj : j = k <;> simp [hj]
    have hu0 : ∀ j, 0 ≤ u j := fun j => by
      have h1 := hy (Fin.castSucc j)
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg h1 (mul_nonneg hlam.le (hsing j))
    have hAu0 : ∀ j, (A *ᵥ u) j ≤ 0 := fun j => by
      rw [hAu j]
      have h1 := hMy j
      nlinarith [mul_nonneg hlam.le (hsing j)]
    have huk : lam ≤ u k := by
      have h1 := hy (Fin.castSucc k)
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      linarith
    have hAuk : (A *ᵥ u) k ≤ -lam := by
      rw [hAu k]
      have := hMy k
      simp only [Pi.single_eq_same, mul_one]
      linarith
    have hq := dotProduct_mulVec_self hA u
    have hle : u ⬝ᵥ A *ᵥ u ≤ u k * (A *ᵥ u) k := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have : ∑ j ∈ Finset.univ.erase k, u j * (A *ᵥ u) j ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hu0 j) (hAu0 j)
      linarith
    nlinarith
  obtain ⟨x, hx0, hx⟩ := hfeas
  refine ⟨x, hx0, fun j => ?_, ?_⟩
  · have := hx (Fin.castSucc j)
    simpa [M, b, mulVec, dotProduct] using this
  · have := hx (Fin.last n)
    simp only [M, b, mulVec, dotProduct, Matrix.of_apply, Fin.lastCases_last] at this
    simp only [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    simp only [mulVec, dotProduct]
    linarith

/-- **Tucker's strict complementarity for antisymmetric matrix games.** Let `A` be an
antisymmetric matrix with at least one strategy. Then there is a Nash equilibrium `z` of the
symmetric game `A` such that every strategy earns at most `0` against `z`, and every strategy
`k` is played by `z` (`z k > 0`) or earns strictly less than `0` against it (`(A z)_k < 0`).

Source: introduced here, as the correction of the source's Lemma 3 (Boone and Piliouras,
arXiv:1910.01334, Section 5), which states the strict decrease for every Nash equilibrium of
maximal support; the existence of such an equilibrium is Tucker's theorem for skew-symmetric
matrices, derived here from Farkas' lemma. -/
theorem exists_isNash_strictComplementarity [NeZero n] (hA : ∀ i j, A i j = -A j i) :
    ∃ z, IsNash A z ∧ (∀ k, (A *ᵥ z) k ≤ 0) ∧ ∀ k, 0 < z k ∨ (A *ᵥ z) k < 0 := by
  choose x hx0 hxA hxk using exists_strict_at hA
  set z' : Fin n → ℝ := ∑ k, x k
  have hz'0 : ∀ i, 0 ≤ z' i := fun i => by
    simp only [z', Finset.sum_apply]
    exact Finset.sum_nonneg fun k _ => hx0 k i
  have hAz' : ∀ j, (A *ᵥ z') j = ∑ k, (A *ᵥ x k) j := fun j => by
    simp only [z', mulVec_sum, Finset.sum_apply]
  have hAz'0 : ∀ j, (A *ᵥ z') j ≤ 0 := fun j => by
    rw [hAz']
    exact Finset.sum_nonpos fun k _ => hxA k j
  have hgap : ∀ k, 1 ≤ z' k - (A *ᵥ z') k := fun k => by
    have hsum : z' k - (A *ᵥ z') k = ∑ l, (x l k - (A *ᵥ x l) k) := by
      rw [hAz', Finset.sum_sub_distrib]
      simp [z', Finset.sum_apply]
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have : 0 ≤ ∑ l ∈ Finset.univ.erase k, (x l k - (A *ᵥ x l) k) :=
      Finset.sum_nonneg fun l _ => by linarith [hx0 l k, hxA l k]
    linarith [hxk k]
  have hS : 0 < ∑ i, z' i := by
    obtain ⟨k⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
    by_contra hS
    have hzero : z' = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hz'0 j).1
        (le_antisymm (not_lt.1 hS) (Finset.sum_nonneg fun j _ => hz'0 j)) i (Finset.mem_univ i)
      simpa using this
    have := hgap k
    rw [hzero, mulVec_zero] at this
    simp at this
    linarith
  set S := ∑ i, z' i
  refine ⟨S⁻¹ • z', ⟨⟨fun i => ?_, ?_⟩, fun q hq => ?_⟩, fun k => ?_, fun k => ?_⟩
  · exact smul_nonneg (inv_nonneg.2 hS.le) (hz'0 i)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hS.ne'
  · rw [dotProduct_mulVec_self hA]
    simp only [dotProduct, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hq.1 j) (mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.2 hS.le) (hAz'0 j))
  · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hS.le) (hAz'0 k)
  · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rcases (hAz'0 k).lt_or_eq with h | h
    · exact Or.inr (mul_neg_of_pos_of_neg (inv_pos.2 hS) h)
    · exact Or.inl (mul_pos (inv_pos.2 hS) (by linarith [hgap k]))

/-- Every Nash equilibrium of an antisymmetric matrix game is supported inside the support of
a strictly complementary Nash equilibrium. -/
theorem pos_of_isNash_of_strictComplementarity (hA : ∀ i j, A i j = -A j i) {z p : Fin n → ℝ}
    (hz : IsNash A z) (hzc : ∀ k, 0 < z k ∨ (A *ᵥ z) k < 0) (hp : IsNash A p) {k : Fin n}
    (hk : 0 < p k) : 0 < z k := by
  have hApz : ∀ j, (A *ᵥ z) j ≤ 0 := IsNash.mulVec_nonpos hA hz
  have hle : p ⬝ᵥ A *ᵥ z ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hp.1.1 j) (hApz j)
  have hge : 0 ≤ p ⬝ᵥ A *ᵥ z := by
    rw [dotProduct_mulVec_swap hA, neg_nonneg]
    exact Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hz.1.1 j) (IsNash.mulVec_nonpos hA hp j)
  have hzero : ∀ j ∈ Finset.univ, p j * (A *ᵥ z) j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hp.1.1 j) (hApz j)).1 (le_antisymm hle hge)
  rcases hzc k with h | h
  · exact h
  · have := hzero k (Finset.mem_univ k)
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hk.ne'
    · exact absurd h' h.ne

private theorem relEntropy_nonneg {p y : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hy : ∀ i, 0 < y i) (hy1 : ∑ i, y i = 1) : 0 ≤ relEntropy p y := by
  have h := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div
    Finset.univ p y (fun i _ => hp i) (fun i _ => hy i)
  rw [hp1, hy1, div_one, Real.log_one, mul_zero] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rcases (hp i).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [Real.log_div h0.ne' (hy i).ne']

/-- **Strict decrease of the relative entropy (corrected Lemma 3).** Let `A` be antisymmetric
with no interior Nash equilibrium, and let `z` be a Nash equilibrium such that every strategy is
played by `z` or earns strictly less than `0` against it. Along a solution `x` of the
replicator equation of `A` with every frequency positive at time `0`, for every `t ≥ 0` the
relative entropy `KL(z ‖ x(t))` has derivative `x(t) · A z`, which is strictly negative.

Source: introduced here, as the correction of the source's Lemma 3 (Boone and Piliouras,
arXiv:1910.01334, Section 5), which claims the strict decrease for every Nash equilibrium of
maximal support; the source does not prove it for an equilibrium chosen this way. -/
theorem hasDerivAt_relEntropy_of_strictComplementarity (hA : ∀ i j, A i j = -A j i)
    (hno : ¬ ∃ p, IsNash A p ∧ ∀ i, 0 < p i) {z : Fin n → ℝ} (hz : IsNash A z)
    (hzc : ∀ k, 0 < z k ∨ (A *ᵥ z) k < 0) {x : ℝ → Fin n → ℝ}
    (hx : IsSolution (fun y => A *ᵥ y) x) (hx0 : ∀ i, 0 < x 0 i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => relEntropy z (x s)) (x t ⬝ᵥ A *ᵥ z) t ∧ x t ⬝ᵥ A *ᵥ z < 0 := by
  have hcont : Continuous fun y : Fin n → ℝ => A *ᵥ y := continuous_mulVec_fitness A
  have hpos : ∀ i, 0 < x t i := fun i => hx.pos_of_pos hcont (hx0 i) ht
  refine ⟨?_, ?_⟩
  · have h := hx.hasDerivAt_relEntropy hz.1.2 ht fun i => (hpos i).ne'
    convert h using 1
    rw [dotProduct_mulVec_self hA (x t), dotProduct_mulVec_swap hA z (x t)]
    ring
  · obtain ⟨k, hk⟩ : ∃ k, (A *ᵥ z) k < 0 := by
      by_contra hall
      push Not at hall
      exact hno ⟨z, hz, fun i => (hzc i).resolve_right
        (not_lt.2 (hall i))⟩
    have hrest : ∑ j ∈ Finset.univ.erase k, x t j * (A *ᵥ z) j ≤ 0 :=
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hpos j).le (IsNash.mulVec_nonpos hA hz j)
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    nlinarith [hpos k]

/-- **Boundary collapse (Theorem 6, with Lemma 3 corrected).** Let `A` be antisymmetric with no
interior Nash equilibrium, and let `p` be a vector such that every Nash equilibrium plays only
strategies that `p` plays, for instance a Nash equilibrium of maximal support. Along a solution
`x` of the replicator equation of `A` from an interior point of the simplex, `x_k(t) → 0` for
every strategy `k` outside the support of `p`.

Source: derived here, for Theorem 6 of Boone and Piliouras (arXiv:1910.01334, Section 5), which
the source attributes to Akin (1984); the source does not prove it as stated, since its Lemma 3
is false for some equilibria of maximal support. -/
theorem tendsto_zero_of_isNash_maximal [NeZero n] (hA : ∀ i j, A i j = -A j i)
    (hno : ¬ ∃ p, IsNash A p ∧ ∀ i, 0 < p i) {p : Fin n → ℝ}
    (hmax : ∀ q, IsNash A q → ∀ k, 0 < q k → 0 < p k) {x : ℝ → Fin n → ℝ}
    (hx : IsSolution (fun y => A *ᵥ y) x) (hx0 : ∀ i, 0 < x 0 i) (hx1 : ∑ i, x 0 i = 1)
    {k : Fin n} (hk : p k = 0) : Tendsto (fun t => x t k) atTop (𝓝 0) := by
  obtain ⟨z, hz, hAz, hzc⟩ := exists_isNash_strictComplementarity hA
  have hzk : z k = 0 := by
    rcases (hz.1.1 k).eq_or_lt with h | h
    · exact h.symm
    · exact absurd (hmax z hz k h) (by rw [hk]; exact lt_irrefl 0)
  have hAzk : (A *ᵥ z) k < 0 := (hzc k).resolve_left (by rw [hzk]; exact lt_irrefl 0)
  have hcont : Continuous fun y : Fin n → ℝ => A *ᵥ y := continuous_mulVec_fitness A
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i := fun t ht i => hx.pos_of_pos hcont (hx0 i) ht
  have hsum : ∀ t, 0 ≤ t → ∑ i, x t i = 1 := fun t ht => hx.sum_eq_one hcont hx1 ht
  have hle1 : ∀ t, 0 ≤ t → ∀ i, x t i ≤ 1 := fun t ht i => by
    rw [← hsum t ht]
    exact Finset.single_le_sum (fun j _ => (hpos t ht j).le) (Finset.mem_univ i)
  set V : ℝ → ℝ := fun t => relEntropy z (x t)
  set g : ℝ → ℝ := fun t => x t ⬝ᵥ A *ᵥ z
  have hderiv : ∀ t, 0 ≤ t → HasDerivAt V (g t) t ∧ g t < 0 := fun t ht =>
    hasDerivAt_relEntropy_of_strictComplementarity hA hno hz hzc hx hx0 ht
  -- `V` is antitone on `[0, ∞)` and bounded below by `0`, so it converges.
  have hanti : AntitoneOn V (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := g)
      (fun t ht => (hderiv t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).1.hasDerivWithinAt)
      fun t ht => (hderiv t (interior_subset ht)).2.le
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht =>
    relEntropy_nonneg hz.1.1 hz.1.2 (hpos t ht) (hsum t ht)
  set W : ℝ → ℝ := fun t => V (max t 0)
  have hWanti : Antitone W := fun s t hst =>
    hanti (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  have hWbdd : BddBelow (range W) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hV0 _ (le_max_right t 0)⟩
  have hVconv : Tendsto V atTop (𝓝 (⨅ t, W t)) := by
    refine (tendsto_atTop_ciInf hWanti hWbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [W, max_eq_left ht]
  -- The derivative `g` is Lipschitz on `[0, ∞)`, so it tends to `0` (Barbălat).
  set C : ℝ := ∑ i, ∑ j, |A i j|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hAx : ∀ t, 0 ≤ t → ∀ i, |(A *ᵥ x t) i| ≤ C := fun t ht i => by
    calc |(A *ᵥ x t) i| ≤ ∑ j, |A i j| * x t j := by
          simp only [mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_of_pos (hpos t ht j)]
      _ ≤ ∑ j, |A i j| := Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (abs_nonneg _) (hle1 t ht j)
      _ ≤ C := Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hmean : ∀ t, 0 ≤ t → |meanFitness (fun y => A *ᵥ y) (x t)| ≤ C := fun t ht => by
    calc |meanFitness (fun y => A *ᵥ y) (x t)| ≤ ∑ i, x t i * |(A *ᵥ x t) i| := by
          simp only [meanFitness]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_pos (hpos t ht i)]
      _ ≤ ∑ i, x t i * C := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hAx t ht i) (hpos t ht i).le
      _ = C := by rw [← Finset.sum_mul, hsum t ht, one_mul]
  set D : ℝ := ∑ i, |(A *ᵥ z) i|
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => abs_nonneg _
  set g' : ℝ → ℝ := fun t => ∑ i, x t i * ((A *ᵥ x t) i - meanFitness (fun y => A *ᵥ y) (x t)) *
    (A *ᵥ z) i
  have hg' : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t := fun t ht => by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hx.hasDerivAt i t ht).mul_const ((A *ᵥ z) i)
    simpa [g, g', dotProduct] using h
  have hg'b : ∀ t, 0 ≤ t → ‖g' t‖₊ ≤ ⟨2 * C * D, by positivity⟩ := fun t ht => by
    refine NNReal.coe_le_coe.1 ?_
    simp only [coe_nnNorm, Real.norm_eq_abs]
    calc |g' t| ≤ ∑ i, |x t i * ((A *ᵥ x t) i - meanFitness (fun y => A *ᵥ y) (x t)) *
          (A *ᵥ z) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 2 * C * |(A *ᵥ z) i| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_mul, abs_of_pos (hpos t ht i)]
          have h1 : |(A *ᵥ x t) i - meanFitness (fun y => A *ᵥ y) (x t)| ≤ 2 * C := by
            calc _ ≤ |(A *ᵥ x t) i| + |meanFitness (fun y => A *ᵥ y) (x t)| := abs_sub _ _
              _ ≤ C + C := add_le_add (hAx t ht i) (hmean t ht)
              _ = 2 * C := by ring
          have h2 := hle1 t ht i
          have h3 := (hpos t ht i).le
          have h4 := abs_nonneg ((A *ᵥ z) i)
          have h5 := abs_nonneg ((A *ᵥ x t) i - meanFitness (fun y => A *ᵥ y) (x t))
          have h6 : x t i * |(A *ᵥ x t) i - meanFitness (fun y => A *ᵥ y) (x t)| ≤ 2 * C := by
            calc _ ≤ 1 * (2 * C) := mul_le_mul h2 h1 h5 zero_le_one
              _ = 2 * C := one_mul _
          exact mul_le_mul_of_nonneg_right h6 h4
      _ = 2 * C * D := by rw [← Finset.mul_sum]
  have hlip : LipschitzOnWith ⟨2 * C * D, by positivity⟩ g (Ici 0) :=
    (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hg' t ht).hasDerivWithinAt) hg'b
  have hg0 : Tendsto g atTop (𝓝 0) :=
    MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith hVconv
      (fun t ht => (hderiv t ht).1) hlip
  -- Each term of `g` is nonpositive, so the `k`-th term tends to `0`.
  have hterm : Tendsto (fun t => x t k * (A *ᵥ z) k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg0 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      rw [show g t = ∑ i, x t i * (A *ᵥ z) i from rfl, ← Finset.add_sum_erase _ _
        (Finset.mem_univ k)]
      have : ∑ j ∈ Finset.univ.erase k, x t j * (A *ᵥ z) j ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hpos t ht j).le (hAz j)
      linarith
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_nonpos_of_nonneg_of_nonpos (hpos t ht k).le hAzk.le
  have := hterm.div_const ((A *ᵥ z) k)
  simpa [mul_div_cancel_right₀ _ hAzk.ne] using this

end Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence
