/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.GameTheory.UnilateralPath
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Monderer–Shapley cycle characterization of exact potential games

For a strategic game with finitely many players and arbitrary nonempty strategy sets, the
following are equivalent: the game admits an exact potential for the costs
`c i s = -G.payoff i s`; every finite closed unilateral path has zero path integral; every
finite simple closed
unilateral path has zero path integral; every four-step simple closed unilateral path has
zero path integral; and every two-player rectangle has zero signed cost circulation.

The main result is `MathlibExt.GameTheory.mondererShapley_cycle_characterization`. An exact
potential makes every closed-path integral telescope to zero. Conversely, vanishing
circulation on rectangles yields an exact potential, defined by integrating costs along
canonical unilateral paths from a base profile.

## References

* Dov Monderer and Lloyd S. Shapley, "Potential Games", Games and Economic Behavior
  14 (1996), 124–143, §2, Theorem 2.8 and Corollary 2.9, doi:10.1006/game.1996.0044.
-/

namespace MathlibExt.GameTheory

/-- **Telescoping sum over `Fin`.** Summing consecutive differences of a sequence indexed by
`Fin (m + 1)` over the `m` steps leaves the last minus the first value. -/
private theorem sum_fin_succ_sub_castSucc {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ k : Fin m, (g k.succ - g k.castSucc) = g (Fin.last m) - g 0 := by
  classical
  set G : ℕ → ℝ := fun t => if h : t < m + 1 then g ⟨t, h⟩ else 0 with hG
  have hterm : ∀ k : Fin m, g k.succ - g k.castSucc = G (k.val + 1) - G k.val := by
    intro k
    have h1 : k.val + 1 < m + 1 := Nat.succ_lt_succ k.isLt
    have h0 : k.val < m + 1 := Nat.lt_succ_of_le k.isLt.le
    have e1 : (⟨k.val + 1, h1⟩ : Fin (m + 1)) = k.succ := by
      ext
      simp [Fin.val_succ]
    have e0 : (⟨k.val, h0⟩ : Fin (m + 1)) = k.castSucc := by
      ext
      simp [Fin.val_castSucc]
    simp only [hG]
    rw [dite_eq_left h1, dite_eq_left h0, e1, e0]
  have hlast : G m = g (Fin.last m) := by
    have hm : m < m + 1 := Nat.lt_succ_self m
    have e : (⟨m, hm⟩ : Fin (m + 1)) = Fin.last m := by
      ext
      simp [Fin.val_last]
    simp only [hG]
    rw [dite_eq_left hm, e]
  have hzero : G 0 = g 0 := by
    have h0m : 0 < m + 1 := Nat.succ_pos m
    have e : (⟨0, h0m⟩ : Fin (m + 1)) = 0 := Fin.mk_zero
    simp only [hG]
    rw [dite_eq_left h0m, e]
  calc ∑ k : Fin m, (g k.succ - g k.castSucc)
      = ∑ k : Fin m, (G (k.val + 1) - G k.val) :=
        Finset.sum_congr rfl (fun k _ => hterm k)
    _ = ∑ i ∈ Finset.range m, (G (i + 1) - G i) :=
      Fin.sum_univ_eq_sum_range (fun t => G (t + 1) - G t) m
    _ = G m - G 0 := Finset.sum_range_sub G m
    _ = g (Fin.last m) - g 0 := by rw [hlast, hzero]

/-- **Exact potentials make closed-path integrals vanish.** If `Φ` is an exact potential for
the costs `c` with `G.payoff i s = -c i s`, each step of a unilateral path contributes the
negated `Φ`-difference along that step, so the integral over a closed path telescopes to
zero. -/
private theorem pathIntegral_eq_zero_of_isClosed_of_isExactPotential
    {ι : Type*} [DecidableEq ι] {S : ι → Type*} {m : ℕ}
    (G : StrategicGame ι S) (c : ι → (∀ i, S i) → ℝ) (Φ : (∀ i, S i) → ℝ)
    (hpayoff : ∀ i s, G.payoff i s = -c i s)
    (hΦ : PotentialGame.IsExactPotential c Φ)
    (γ : UnilateralPath S m) (hclosed : γ.IsClosed) :
    γ.pathIntegral G = 0 := by
  have hterm : ∀ k : Fin m, (G.payoff (γ.mover k) (γ.profile k.succ)
      - G.payoff (γ.mover k) (γ.profile k.castSucc))
      = -(Φ (γ.profile k.succ) - Φ (γ.profile k.castSucc)) := by
    intro k
    have hstep : γ.profile k.succ = Function.update (γ.profile k.castSucc)
        (γ.mover k) (γ.profile k.succ (γ.mover k)) :=
      (isUnilateralStep_iff_ne_and_eq_update.mp (γ.step k)).2
    have hΦk := hΦ (γ.profile k.castSucc) (γ.mover k) (γ.profile k.succ (γ.mover k))
    rw [← hstep] at hΦk
    simp only [hpayoff] at hΦk ⊢
    linarith
  rw [γ.pathIntegral_eq_sum G]
  simp only [hterm, Finset.sum_neg_distrib]
  have htel : ∑ k : Fin m, (Φ (γ.profile k.succ) - Φ (γ.profile k.castSucc))
      = Φ (γ.profile (Fin.last m)) - Φ (γ.profile 0) :=
    sum_fin_succ_sub_castSucc (fun j => Φ (γ.profile j))
  rw [htel]
  have hclosed' : γ.profile (Fin.last m) = γ.profile 0 := hclosed
  rw [hclosed', sub_self, neg_zero]

/-- **Two-player rectangle condition.** For distinct players `i ≠ j`, the signed cost
circulation around every rectangle (varying `i`'s strategy between `a`, `a'` and `j`'s
between `b`, `b'`, others fixed) vanishes. -/
private def RectCond {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (c : ι → (∀ k, S k) → ℝ) : Prop :=
  ∀ (i j : ι), i ≠ j → ∀ (s : ∀ k, S k) (a a' : S i) (b b' : S j),
    c i (Function.update (Function.update s i a') j b)
    - c i (Function.update (Function.update s i a) j b)
    + c j (Function.update (Function.update s i a') j b')
    - c j (Function.update (Function.update s i a') j b)
    + c i (Function.update (Function.update s i a) j b')
    - c i (Function.update (Function.update s i a') j b')
    + c j (Function.update (Function.update s i a) j b)
    - c j (Function.update (Function.update s i a) j b') = 0

/-- **Canonical-path intermediate profiles.** With players enumerated by `e : ι ≃ Fin n`,
`midPt s₀ n e s t` agrees with the target profile `s` on players listed before stage `t`
and with the base profile `s₀` elsewhere. -/
private def midPt {ι : Type*} {S : ι → Type*} (s₀ : ∀ i, S i) (n : ℕ) (e : ι ≃ Fin n)
    (s : ∀ i, S i) (t : ℕ) : ∀ i, S i :=
  fun j => if (e j).val < t then s j else s₀ j

/-- Intermediate profiles agree when the targets agree on all listed players. -/
private theorem midPt_of_agree {ι : Type*} {S : ι → Type*} (s₀ : ∀ i, S i) (n : ℕ)
    (e : ι ≃ Fin n) (s' s : ∀ i, S i) (t : ℕ)
    (h : ∀ j, (e j).val < t → s' j = s j) :
    midPt s₀ n e s' t = midPt s₀ n e s t := by
  funext j
  simp only [midPt]
  by_cases ht : (e j).val < t
  · rw [ite_eq_left ht, ite_eq_left ht, h j ht]
  · rw [ite_eq_right ht, ite_eq_right ht]

/-- A unilateral deviation is invisible at stages not yet reaching the deviator. -/
private theorem midPt_update_le {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (s₀ : ∀ i, S i) (n : ℕ) (e : ι ≃ Fin n)
    (s : ∀ i, S i) (i : ι) (a : S i) (t : ℕ) (ht : t ≤ (e i).val) :
    midPt s₀ n e (Function.update s i a) t = midPt s₀ n e s t := by
  apply midPt_of_agree
  intro j hj
  have hji : j ≠ i := by
    intro hcon
    subst hcon
    exact absurd hj (not_lt_of_ge ht)
  exact Function.update_of_ne hji a s

/-- Past the deviator's stage, the deviated intermediate profile is the update. -/
private theorem midPt_update_gt {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (s₀ : ∀ i, S i) (n : ℕ) (e : ι ≃ Fin n)
    (s : ∀ i, S i) (i : ι) (a : S i) (t : ℕ) (ht : (e i).val < t) :
    midPt s₀ n e (Function.update s i a) t
      = Function.update (midPt s₀ n e s t) i a := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [midPt, ite_eq_left ht, Function.update_self]
  · rw [Function.update_of_ne hj]
    simp only [midPt]
    by_cases htj : (e j).val < t
    · rw [ite_eq_left htj, ite_eq_left htj, Function.update_of_ne hj]
    · rw [ite_eq_right htj, ite_eq_right htj]

/-- The final intermediate profile is the target itself. -/
private theorem midPt_self {ι : Type*} {S : ι → Type*}
    (s₀ : ∀ i, S i) (n : ℕ) (e : ι ≃ Fin n) (s : ∀ i, S i) :
    midPt s₀ n e s n = s := by
  funext j
  simp only [midPt, ite_eq_left (e j).isLt]

/-- Each canonical step updates the newly listed player to the target strategy. -/
private theorem midPt_succ {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (s₀ : ∀ i, S i) (n : ℕ) (e : ι ≃ Fin n)
    (s : ∀ i, S i) (k : ℕ) (hk : k < n) :
    midPt s₀ n e s (k + 1)
      = Function.update (midPt s₀ n e s k) (e.symm ⟨k, hk⟩)
        (s (e.symm ⟨k, hk⟩)) := by
  have hval : (e (e.symm ⟨k, hk⟩)).val = k := by rw [Equiv.apply_symm_apply]
  funext j
  by_cases hj : j = e.symm ⟨k, hk⟩
  · subst hj
    simp only [midPt, hval]
    rw [ite_eq_left (Nat.lt_succ_self k), Function.update_self]
  · simp only [midPt, Function.update_of_ne hj]
    have hne : (e j).val ≠ k := by
      intro hcon
      apply hj
      exact e.injective (Fin.ext (by rw [hval]; exact hcon))
    by_cases htj : (e j).val < k
    · have htk : (e j).val < k + 1 := by omega
      rw [ite_eq_left htk, ite_eq_left htj]
    · have hnt : ¬ (e j).val < k + 1 := by omega
      rw [ite_eq_right hnt, ite_eq_right htj]

/-- **Cost change along one canonical step.** At stage `k < n` this is the newly listed
player's cost change between consecutive intermediate profiles, and zero for `k ≥ n`. -/
private def stepCost {ι : Type*} {S : ι → Type*} (c : ι → (∀ i, S i) → ℝ)
    (s₀ : ∀ i, S i) (n : ℕ) (e : ι ≃ Fin n) (s : ∀ i, S i) (k : ℕ) : ℝ :=
  if h : k < n then
    (c (e.symm ⟨k, h⟩) (midPt s₀ n e s (k + 1))
      - c (e.symm ⟨k, h⟩) (midPt s₀ n e s k))
  else 0

/-- Stages before the deviator contribute equally to the deviated and plain costs. -/
private theorem stepCost_eq_of_lt {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (c : ι → (∀ i, S i) → ℝ) (s₀ : ∀ i, S i) (n : ℕ) (e : ι ≃ Fin n)
    (s : ∀ i, S i) (i : ι) (a : S i) (k : ℕ) (hkn : k < n)
    (hkr : k < (e i).val) :
    stepCost c s₀ n e (Function.update s i a) k = stepCost c s₀ n e s k := by
  unfold stepCost
  rw [dite_eq_left hkn, dite_eq_left hkn]
  rw [midPt_update_le s₀ n e s i a (k + 1) (by omega : k + 1 ≤ (e i).val),
    midPt_update_le s₀ n e s i a k (le_of_lt hkr)]

/-- **Step-cost differences telescope along the deviator's costs.** From the deviator's
stage on, the deviated-minus-plain step cost at stage `k` is the consecutive difference
of `i`'s cost gap between the deviated and plain intermediate profiles: directly at the
deviator's own stage, and by the rectangle condition past it. -/
private theorem stepCost_sub_eq {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (c : ι → (∀ i, S i) → ℝ) (s₀ : ∀ i, S i) (n : ℕ) (e : ι ≃ Fin n)
    (hrect : RectCond c)
    (s : ∀ i, S i) (i : ι) (a : S i) (k : ℕ)
    (hkr : (e i).val ≤ k) (hkn : k < n) :
    stepCost c s₀ n e (Function.update s i a) k - stepCost c s₀ n e s k
      = (c i (midPt s₀ n e (Function.update s i a) (k + 1))
          - c i (midPt s₀ n e s (k + 1)))
        - (c i (midPt s₀ n e (Function.update s i a) k)
          - c i (midPt s₀ n e s k)) := by
  by_cases hk : k = (e i).val
  · subst hk
    have harg : (⟨(e i).val, hkn⟩ : Fin n) = e i := Fin.ext rfl
    have hmov : e.symm ⟨(e i).val, hkn⟩ = i := by rw [harg, Equiv.symm_apply_apply]
    have hmid : midPt s₀ n e (Function.update s i a) (e i).val
        = midPt s₀ n e s (e i).val :=
      midPt_update_le s₀ n e s i a _ le_rfl
    unfold stepCost
    rw [dite_eq_left hkn, dite_eq_left hkn, hmov, hmid]
    linarith
  · have hkr' : (e i).val < k := by omega
    have hne : e.symm ⟨k, hkn⟩ ≠ i := by
      intro hcon
      apply hk
      have h2 : (e i).val = k := by rw [← hcon, Equiv.apply_symm_apply]
      exact h2.symm
    have hkr1 : (e i).val < k + 1 := by omega
    have hpi : (midPt s₀ n e s k) i = s i := by
      simp only [midPt, ite_eq_left hkr']
    have hpi1 : (midPt s₀ n e s (k + 1)) i = s i := by
      simp only [midPt, ite_eq_left hkr1]
    have hA : Function.update (Function.update (midPt s₀ n e s k) (e.symm ⟨k, hkn⟩)
          ((midPt s₀ n e s k) (e.symm ⟨k, hkn⟩))) i ((midPt s₀ n e s k) i)
          = midPt s₀ n e s k := by
      rw [Function.update_eq_self, Function.update_eq_self]
    have hB : Function.update (Function.update (midPt s₀ n e s k) (e.symm ⟨k, hkn⟩)
          (s (e.symm ⟨k, hkn⟩))) i ((midPt s₀ n e s k) i)
          = midPt s₀ n e s (k + 1) := by
      rw [← midPt_succ s₀ n e s k hkn, hpi, ← hpi1, Function.update_eq_self]
    have hC : Function.update (Function.update (midPt s₀ n e s k) (e.symm ⟨k, hkn⟩)
          (s (e.symm ⟨k, hkn⟩))) i a
          = midPt s₀ n e (Function.update s i a) (k + 1) := by
      rw [← midPt_succ s₀ n e s k hkn]
      exact (midPt_update_gt s₀ n e s i a (k + 1) hkr1).symm
    have hD : Function.update (Function.update (midPt s₀ n e s k) (e.symm ⟨k, hkn⟩)
          ((midPt s₀ n e s k) (e.symm ⟨k, hkn⟩))) i a
          = midPt s₀ n e (Function.update s i a) k := by
      rw [Function.update_eq_self]
      exact (midPt_update_gt s₀ n e s i a k hkr').symm
    have hrectk := hrect (e.symm ⟨k, hkn⟩) i hne (midPt s₀ n e s k)
      ((midPt s₀ n e s k) (e.symm ⟨k, hkn⟩)) (s (e.symm ⟨k, hkn⟩))
      ((midPt s₀ n e s k) i) a
    rw [hA, hB, hC, hD] at hrectk
    unfold stepCost
    rw [dite_eq_left hkn, dite_eq_left hkn]
    linarith

/-- **Canonical-path potential.** The sum, over all player stages, of the step costs along
the canonical unilateral path from the base profile `s₀` to `s`. -/
private def potentialOfRect {ι : Type*} {S : ι → Type*}
    (c : ι → (∀ i, S i) → ℝ) (s₀ : ∀ i, S i) (n : ℕ) (e : ι ≃ Fin n)
    (s : ∀ i, S i) : ℝ :=
  ∑ k ∈ Finset.range n, stepCost c s₀ n e s k

/-- **Vanishing rectangle circulation yields an exact potential.** Integrating costs along
canonical paths from a base profile gives a function whose unilateral differences are the
deviator's cost differences, since step-cost differences telescope. -/
private theorem exists_isExactPotential_of_rect
    {ι : Type*} [Finite ι] [DecidableEq ι] {S : ι → Type*}
    (G : StrategicGame ι S) (c : ι → (∀ k, S k) → ℝ) (hrect : RectCond c) :
    ∃ Φ : (∀ i, S i) → ℝ, PotentialGame.IsExactPotential c Φ := by
  classical
  set n : ℕ := @Fintype.card ι (Fintype.ofFinite ι)
  set e : ι ≃ Fin n := @Fintype.equivFin ι (Fintype.ofFinite ι)
  set s₀ : ∀ i, S i := fun i => Classical.choice (G.strategy_nonempty i)
  refine ⟨potentialOfRect c s₀ n e, ?_⟩
  intro s i a
  have hmain : potentialOfRect c s₀ n e (Function.update s i a)
      - potentialOfRect c s₀ n e s
      = c i (Function.update s i a) - c i s := by
    have hsub : (∑ k ∈ Finset.range n, stepCost c s₀ n e (Function.update s i a) k)
        - (∑ k ∈ Finset.range n, stepCost c s₀ n e s k)
        = ∑ k ∈ Finset.range n,
          (stepCost c s₀ n e (Function.update s i a) k - stepCost c s₀ n e s k) :=
      (Finset.sum_sub_distrib
        (fun k => stepCost c s₀ n e (Function.update s i a) k)
        (fun k => stepCost c s₀ n e s k)).symm
    have hsplit : (∑ k ∈ Finset.range (e i).val,
          (stepCost c s₀ n e (Function.update s i a) k - stepCost c s₀ n e s k))
        + (∑ k ∈ Finset.Ico (e i).val n,
          (stepCost c s₀ n e (Function.update s i a) k - stepCost c s₀ n e s k))
        = ∑ k ∈ Finset.range n,
          (stepCost c s₀ n e (Function.update s i a) k - stepCost c s₀ n e s k) :=
      Finset.sum_range_add_sum_Ico
        (fun k => stepCost c s₀ n e (Function.update s i a) k - stepCost c s₀ n e s k)
        (show (e i).val ≤ n from (e i).isLt.le)
    have hzero : ∑ k ∈ Finset.range (e i).val,
        (stepCost c s₀ n e (Function.update s i a) k - stepCost c s₀ n e s k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [stepCost_eq_of_lt c s₀ n e s i a k (lt_of_lt_of_le hk (e i).isLt.le) hk,
        sub_self]
    have hterm : ∀ k ∈ Finset.Ico (e i).val n,
        (stepCost c s₀ n e (Function.update s i a) k - stepCost c s₀ n e s k)
        = (c i (midPt s₀ n e (Function.update s i a) (k + 1))
            - c i (midPt s₀ n e s (k + 1)))
          - (c i (midPt s₀ n e (Function.update s i a) k)
            - c i (midPt s₀ n e s k)) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact stepCost_sub_eq c s₀ n e hrect s i a k hk.1 hk.2
    have hsumG : ∑ k ∈ Finset.Ico (e i).val n,
        (stepCost c s₀ n e (Function.update s i a) k - stepCost c s₀ n e s k)
        = ∑ k ∈ Finset.Ico (e i).val n,
          ((c i (midPt s₀ n e (Function.update s i a) (k + 1))
              - c i (midPt s₀ n e s (k + 1)))
            - (c i (midPt s₀ n e (Function.update s i a) k)
              - c i (midPt s₀ n e s k))) :=
      Finset.sum_congr rfl hterm
    have htelescope : ∑ k ∈ Finset.Ico (e i).val n,
        ((c i (midPt s₀ n e (Function.update s i a) (k + 1))
            - c i (midPt s₀ n e s (k + 1)))
          - (c i (midPt s₀ n e (Function.update s i a) k)
            - c i (midPt s₀ n e s k)))
        = (c i (midPt s₀ n e (Function.update s i a) n) - c i (midPt s₀ n e s n))
          - (c i (midPt s₀ n e (Function.update s i a) (e i).val)
            - c i (midPt s₀ n e s (e i).val)) := by
      have h1 : ∑ k ∈ Finset.Ico (e i).val n,
          ((c i (midPt s₀ n e (Function.update s i a) (k + 1))
              - c i (midPt s₀ n e s (k + 1)))
            - (c i (midPt s₀ n e (Function.update s i a) k)
              - c i (midPt s₀ n e s k)))
          = (∑ k ∈ Finset.range n,
            ((c i (midPt s₀ n e (Function.update s i a) (k + 1))
                - c i (midPt s₀ n e s (k + 1)))
              - (c i (midPt s₀ n e (Function.update s i a) k)
                - c i (midPt s₀ n e s k))))
            - (∑ k ∈ Finset.range (e i).val,
              ((c i (midPt s₀ n e (Function.update s i a) (k + 1))
                  - c i (midPt s₀ n e s (k + 1)))
                - (c i (midPt s₀ n e (Function.update s i a) k)
                  - c i (midPt s₀ n e s k)))) :=
        Finset.sum_Ico_eq_sub
          (fun k => (c i (midPt s₀ n e (Function.update s i a) (k + 1))
              - c i (midPt s₀ n e s (k + 1)))
            - (c i (midPt s₀ n e (Function.update s i a) k)
              - c i (midPt s₀ n e s k)))
          (show (e i).val ≤ n from (e i).isLt.le)
      have h2 : ∑ k ∈ Finset.range n,
          ((c i (midPt s₀ n e (Function.update s i a) (k + 1))
              - c i (midPt s₀ n e s (k + 1)))
            - (c i (midPt s₀ n e (Function.update s i a) k)
              - c i (midPt s₀ n e s k)))
          = (c i (midPt s₀ n e (Function.update s i a) n) - c i (midPt s₀ n e s n))
            - (c i (midPt s₀ n e (Function.update s i a) 0)
              - c i (midPt s₀ n e s 0)) :=
        Finset.sum_range_sub
          (fun t => c i (midPt s₀ n e (Function.update s i a) t)
            - c i (midPt s₀ n e s t)) n
      have h3 : ∑ k ∈ Finset.range (e i).val,
          ((c i (midPt s₀ n e (Function.update s i a) (k + 1))
              - c i (midPt s₀ n e s (k + 1)))
            - (c i (midPt s₀ n e (Function.update s i a) k)
              - c i (midPt s₀ n e s k)))
          = (c i (midPt s₀ n e (Function.update s i a) (e i).val)
              - c i (midPt s₀ n e s (e i).val))
            - (c i (midPt s₀ n e (Function.update s i a) 0)
              - c i (midPt s₀ n e s 0)) :=
        Finset.sum_range_sub
          (fun t => c i (midPt s₀ n e (Function.update s i a) t)
            - c i (midPt s₀ n e s t)) (e i).val
      rw [h1, h2, h3]
      ring
    unfold potentialOfRect
    rw [hsub, ← hsplit, hzero, zero_add, hsumG, htelescope]
    rw [midPt_self s₀ n e (Function.update s i a), midPt_self s₀ n e s]
    rw [midPt_update_le s₀ n e s i a _ le_rfl]
    ring
  exact hmain.symm

/-- **Vanishing four-cycle integrals imply vanishing rectangle circulation.** A two-player
rectangle with distinct strategies on both sides is the profile sequence of a simple closed
four-step unilateral path, so its signed cost circulation is the negated path integral;
degenerate rectangles (a repeated strategy) vanish by direct algebra. -/
private theorem rect_eq_zero_of_four
    {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (G : StrategicGame ι S) (c : ι → (∀ k, S k) → ℝ)
    (hc : ∀ i s, c i s = -G.payoff i s)
    (hfour : ∀ γ : UnilateralPath S 4, γ.IsSimpleClosed → γ.pathIntegral G = 0)
    (i j : ι) (hij : i ≠ j)
    (s : ∀ k, S k) (a a' : S i) (b b' : S j) :
    c i (Function.update (Function.update s i a') j b)
    - c i (Function.update (Function.update s i a) j b)
    + c j (Function.update (Function.update s i a') j b')
    - c j (Function.update (Function.update s i a') j b)
    + c i (Function.update (Function.update s i a) j b')
    - c i (Function.update (Function.update s i a') j b')
    + c j (Function.update (Function.update s i a) j b)
    - c j (Function.update (Function.update s i a) j b') = 0 := by
  classical
  set A := Function.update (Function.update s i a) j b with hA
  set B := Function.update (Function.update s i a') j b with hB
  set C := Function.update (Function.update s i a') j b' with hC
  set D := Function.update (Function.update s i a) j b' with hD
  by_cases haa : a = a'
  · subst haa
    have hBA : B = A := by rw [hB, hA]
    have hDC : D = C := by rw [hD, hC]
    rw [hBA, hDC]
    ring
  by_cases hbb : b = b'
  · subst hbb
    have hCB : C = B := by rw [hC, hB]
    have hDA : D = A := by rw [hD, hA]
    rw [hCB, hDA]
    ring
  have hAi : A i = a := by rw [hA, Function.update_of_ne hij, Function.update_self]
  have hAj : A j = b := by rw [hA, Function.update_self]
  have hBi : B i = a' := by rw [hB, Function.update_of_ne hij, Function.update_self]
  have hBj : B j = b := by rw [hB, Function.update_self]
  have hCi : C i = a' := by rw [hC, Function.update_of_ne hij, Function.update_self]
  have hCj : C j = b' := by rw [hC, Function.update_self]
  have hDi : D i = a := by rw [hD, Function.update_of_ne hij, Function.update_self]
  have hDj : D j = b' := by rw [hD, Function.update_self]
  have hBAk : ∀ k, k ≠ i → B k = A k := by
    intro k hki
    rw [hB, hA]
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, Function.update_self]
    · simp only [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hCBk : ∀ k, k ≠ j → C k = B k := by
    intro k hkj
    rw [hC, hB]
    by_cases hki : k = i
    · subst hki
      rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
    · simp only [Function.update_of_ne hki, Function.update_of_ne hkj]
  have hDCk : ∀ k, k ≠ i → D k = C k := by
    intro k hki
    rw [hD, hC]
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, Function.update_self]
    · simp only [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hADk : ∀ k, k ≠ j → A k = D k := by
    intro k hkj
    rw [hA, hD]
    by_cases hki : k = i
    · subst hki
      rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
    · simp only [Function.update_of_ne hki, Function.update_of_ne hkj]
  have step0 : IsUnilateralStep i A B := by
    refine ⟨?_, hBAk⟩
    rw [hBi, hAi]
    exact Ne.symm haa
  have step1 : IsUnilateralStep j B C := by
    refine ⟨?_, hCBk⟩
    rw [hCj, hBj]
    exact Ne.symm hbb
  have step2 : IsUnilateralStep i C D := by
    refine ⟨?_, hDCk⟩
    rw [hDi, hCi]
    exact haa
  have step3 : IsUnilateralStep j D A := by
    refine ⟨?_, hADk⟩
    rw [hAj, hDj]
    exact hbb
  have hstep : ∀ k : Fin 4, IsUnilateralStep ((![i, j, i, j] : Fin 4 → ι) k)
      ((![A, B, C, D, A] : Fin 5 → ∀ k, S k) k.castSucc)
      ((![A, B, C, D, A] : Fin 5 → ∀ k, S k) k.succ) := by
    intro k
    fin_cases k
    · simpa using step0
    · simpa using step1
    · simpa using step2
    · simpa using step3
  have hclosed : UnilateralPath.IsClosed
      { profile := ![A, B, C, D, A], mover := ![i, j, i, j], step := hstep } := by
    change ((![A, B, C, D, A] : Fin 5 → ∀ k, S k) (Fin.last 4))
      = ((![A, B, C, D, A] : Fin 5 → ∀ k, S k) 0)
    have hlast4 : Fin.last 4 = (4 : Fin 5) := rfl
    rw [hlast4]
    simp
  have hAB : A ≠ B := by
    intro hcon
    have h' : A i = B i := congrArg (fun s => s i) hcon
    rw [hAi, hBi] at h'
    exact haa h'
  have hAC : A ≠ C := by
    intro hcon
    have h' : A i = C i := congrArg (fun s => s i) hcon
    rw [hAi, hCi] at h'
    exact haa h'
  have hAD : A ≠ D := by
    intro hcon
    have h' : A j = D j := congrArg (fun s => s j) hcon
    rw [hAj, hDj] at h'
    exact hbb h'
  have hBC : B ≠ C := by
    intro hcon
    have h' : B j = C j := congrArg (fun s => s j) hcon
    rw [hBj, hCj] at h'
    exact hbb h'
  have hBD : B ≠ D := by
    intro hcon
    have h' : B j = D j := congrArg (fun s => s j) hcon
    rw [hBj, hDj] at h'
    exact hbb h'
  have hCD : C ≠ D := by
    intro hcon
    have h' : C i = D i := congrArg (fun s => s i) hcon
    rw [hCi, hDi] at h'
    exact Ne.symm haa h'
  have hinj : Function.Injective (fun k : Fin 4 =>
      ((![A, B, C, D, A] : Fin 5 → ∀ k, S k) k.castSucc)) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> first
      | rfl
      | exact absurd (hxy : A = B) hAB
      | exact absurd (hxy : B = A) hAB.symm
      | exact absurd (hxy : A = C) hAC
      | exact absurd (hxy : C = A) hAC.symm
      | exact absurd (hxy : A = D) hAD
      | exact absurd (hxy : D = A) hAD.symm
      | exact absurd (hxy : B = C) hBC
      | exact absurd (hxy : C = B) hBC.symm
      | exact absurd (hxy : B = D) hBD
      | exact absurd (hxy : D = B) hBD.symm
      | exact absurd (hxy : C = D) hCD
      | exact absurd (hxy : D = C) hCD.symm
  have hsc : UnilateralPath.IsSimpleClosed
      { profile := ![A, B, C, D, A], mover := ![i, j, i, j], step := hstep } :=
    (UnilateralPath.isSimpleClosed_iff _).mpr ⟨hclosed, hinj⟩
  have hsum : (G.payoff i B - G.payoff i A) + (G.payoff j C - G.payoff j B)
      + (G.payoff i D - G.payoff i C) + (G.payoff j A - G.payoff j D) = 0 := by
    have hzero := hfour _ hsc
    rw [UnilateralPath.pathIntegral_eq_sum, Fin.sum_univ_four] at hzero
    simpa using hzero
  simp only [hc] at hsum ⊢
  linarith

/-- **Monderer–Shapley cycle characterization.** For finitely many players with arbitrary
nonempty strategy sets, the following five conditions are equivalent: an exact potential
exists; every finite closed unilateral path has zero integral; every finite simple closed
unilateral path has zero integral; every four-step simple closed unilateral path has zero
integral; and every two-player rectangle has zero signed cost circulation.

Costs are `c i s = -G.payoff i s`. The existing path integral uses payoff changes, so its
negative is the cost integral and their zero conditions coincide. Strategy nonemptiness is
part of `StrategicGame`; strategy sets need not be finite. Four steps have five profiles,
with the repeated terminal profile excluded from simplicity. Rectangle choices may repeat.

Source: Dov Monderer and Lloyd S. Shapley, "Potential Games", Games and Economic Behavior
14 (1996), 124–143, §2, Theorem 2.8 and Corollary 2.9, doi:10.1006/game.1996.0044. -/
public theorem mondererShapley_cycle_characterization
    {ι : Type*} [Finite ι] [DecidableEq ι] {S : ι → Type*} (G : StrategicGame ι S) :
    let c : ι → (∀ i, S i) → ℝ := fun i s => -G.payoff i s
    let hasPotential : Prop := ∃ Φ : (∀ i, S i) → ℝ, PotentialGame.IsExactPotential c Φ
    (hasPotential ↔
      ∀ (m : ℕ) (γ : UnilateralPath S m), γ.IsClosed → γ.pathIntegral G = 0) ∧
    (hasPotential ↔
      ∀ (m : ℕ) (γ : UnilateralPath S m), γ.IsSimpleClosed → γ.pathIntegral G = 0) ∧
    (hasPotential ↔
      ∀ γ : UnilateralPath S 4, γ.IsSimpleClosed → γ.pathIntegral G = 0) ∧
    (hasPotential ↔
      ∀ (i j : ι), i ≠ j →
        ∀ (s : ∀ k, S k) (a a' : S i) (b b' : S j),
          let A := Function.update (Function.update s i a) j b
          let B := Function.update (Function.update s i a') j b
          let C := Function.update (Function.update s i a') j b'
          let D := Function.update (Function.update s i a) j b'
          c i B - c i A + c j C - c j B + c i D - c i C + c j A - c j D = 0)
    := by
  intro c hp
  have hc : ∀ (i : ι) (s : ∀ k, S k), c i s = -G.payoff i s := fun i s => rfl
  have hpayoff : ∀ (i : ι) (s : ∀ k, S k), G.payoff i s = -c i s :=
    fun i s => (neg_neg _).symm
  have link1 : hp → ∀ (m : ℕ) (γ : UnilateralPath S m),
      γ.IsClosed → γ.pathIntegral G = 0 := by
    intro h m γ hγ
    obtain ⟨Φ, hΦ⟩ :=
      (h : ∃ Φ : (∀ i, S i) → ℝ, PotentialGame.IsExactPotential c Φ)
    exact pathIntegral_eq_zero_of_isClosed_of_isExactPotential G c Φ hpayoff hΦ γ hγ
  have c2c3 : (∀ (m : ℕ) (γ : UnilateralPath S m),
        γ.IsClosed → γ.pathIntegral G = 0)
      → (∀ (m : ℕ) (γ : UnilateralPath S m),
        γ.IsSimpleClosed → γ.pathIntegral G = 0) :=
    fun h m γ hγ => h m γ hγ.1
  have c3c4 : (∀ (m : ℕ) (γ : UnilateralPath S m),
        γ.IsSimpleClosed → γ.pathIntegral G = 0)
      → (∀ γ : UnilateralPath S 4, γ.IsSimpleClosed → γ.pathIntegral G = 0) :=
    fun h γ hγ => h 4 γ hγ
  have link4 : (∀ γ : UnilateralPath S 4, γ.IsSimpleClosed → γ.pathIntegral G = 0)
      → (∀ (i j : ι), i ≠ j →
        ∀ (s : ∀ k, S k) (a a' : S i) (b b' : S j),
          let A := Function.update (Function.update s i a) j b
          let B := Function.update (Function.update s i a') j b
          let C := Function.update (Function.update s i a') j b'
          let D := Function.update (Function.update s i a) j b'
          c i B - c i A + c j C - c j B + c i D - c i C + c j A - c j D = 0) := by
    intro h i j hij s a a' b b' A B C D
    exact rect_eq_zero_of_four G c hc h i j hij s a a' b b'
  have toRectCond : (∀ (i j : ι), i ≠ j →
        ∀ (s : ∀ k, S k) (a a' : S i) (b b' : S j),
          let A := Function.update (Function.update s i a) j b
          let B := Function.update (Function.update s i a') j b
          let C := Function.update (Function.update s i a') j b'
          let D := Function.update (Function.update s i a) j b'
          c i B - c i A + c j C - c j B + c i D - c i C + c j A - c j D = 0)
      → RectCond c := by
    intro h i j hij s a a' b b'
    exact h i j hij s a a' b b'
  have link5 : (∀ (i j : ι), i ≠ j →
        ∀ (s : ∀ k, S k) (a a' : S i) (b b' : S j),
          let A := Function.update (Function.update s i a) j b
          let B := Function.update (Function.update s i a') j b
          let C := Function.update (Function.update s i a') j b'
          let D := Function.update (Function.update s i a) j b'
          c i B - c i A + c j C - c j B + c i D - c i C + c j A - c j D = 0)
      → hp := by
    intro h
    exact exists_isExactPotential_of_rect G c (toRectCond h)
  refine ⟨⟨link1, fun h => link5 (link4 (c3c4 (c2c3 h)))⟩,
    ⟨fun h => c2c3 (link1 h), fun h => link5 (link4 (c3c4 h))⟩,
    ⟨fun h => c3c4 (c2c3 (link1 h)), fun h => link5 (link4 h)⟩,
    ⟨fun h => link4 (c3c4 (c2c3 (link1 h))), link5⟩⟩

end MathlibExt.GameTheory
