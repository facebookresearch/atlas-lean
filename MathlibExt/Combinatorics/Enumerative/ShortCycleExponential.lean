/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq
import MathlibExt.RingTheory.MvPowerSeries.Exponential

/-! # Exponentiating short cycles and increasing the cycle-length bound -/

namespace MetaMathlibExt

open PowerSeries

/-- **Logarithm of the generating function of permutations with short cycles.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 2$ an integer, and work with formal power
series in $u$ over $R$. For a permutation $\sigma$ write $e(\sigma)$ for its number of excedances
(points $i$ with $\sigma(i) > i$). Let
$C^{r-}(x,u) = \sum_{n=1}^{r} \sum_{\sigma} x^{e(\sigma)} u^n/n!$, the inner sum over the
permutations of $n$ points that consist of a single cycle, and let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n!$, the inner sum over the
permutations of $n$ points all of whose cycles, fixed points included, have length at most $r$.
Then $\exp C^{r-}(x,u) = A^{r-}(x,u)$, that is, $C^{r-}(x,u) = \ln A^{r-}(x,u)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, [Corollary 12, (15), p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=8).
The logarithmic identity is expressed here by formal exponential substitution. -/
public theorem exp_circularRMinusPermEGF_eq_rMinusAssociatedPermEGF {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (r : ℕ) (hr : 2 ≤ r) :
    PowerSeries.subst
        (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 := by
  rw [circularRMinusPermEGF_eq x r (by omega), rMinusAssociatedPermEGF_eq_exp x r hr]

private noncomputable abbrev cycles {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (P : ℕ → Prop) [DecidablePred P] : PowerSeries R :=
  permExcedanceCycleEGF (fun n σ ↦ (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ P n) x 1

private lemma only_fixed {r n : ℕ} (hr : r ≤ 1) (σ : Equiv.Perm (Fin n))
    (h : IsRMinusAssociatedCyclePerm r n σ) : σ = 1 := by
  apply Equiv.Perm.cycleType_eq_zero.mp
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro k hk
  have h₂ := Equiv.Perm.two_le_of_mem_cycleType hk
  have h₁ := h.2 k (Multiset.mem_toFinset.mpr hk)
  omega

-- The degenerate bounds are useful for starting the recurrence: at zero only the
-- empty permutation survives, while at one the identity survives in every degree.
private lemma bounded_exp {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (r : ℕ) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 =
      subst (cycles x (· ≤ r)) (exp R) := by
  rcases r with _ | (_ | r)
  · have hc : cycles x (· ≤ 0) = 0 := by
      ext n; rw [cycles, coeff_permExcedanceCycleEGF]; cases n <;> simp
    rw [hc]
    have hexp : subst (0 : PowerSeries R) (exp R) = 1 := by
      rw [← MvPowerSeries.expOfConstantCoeffZero_eq_subst _ (map_zero _),
        MvPowerSeries.expOfConstantCoeffZero_zero]
    rw [hexp]; ext n; rw [coeff_permExcedanceCycleEGF, coeff_one]
    cases n with
    | zero =>
      have h : IsRMinusAssociatedCyclePerm 0 0 (1 : Equiv.Perm (Fin 0)) := by
        simp [IsRMinusAssociatedCyclePerm]
      simp [Finset.filter_singleton, h, excedanceCount]
    | succ n =>
      have hnone (σ : Equiv.Perm (Fin (n + 1))) : ¬ IsRMinusAssociatedCyclePerm 0 _ σ := by
        intro h; obtain rfl := only_fixed (by decide) σ h
        exact (by decide : ¬1 ≤ 0) (h.1 0 rfl)
      simp [hnone]
  · have hfilter (n : ℕ) (σ : Equiv.Perm (Fin n)) : IsRMinusAssociatedCyclePerm 1 n σ ↔ σ = 1 :=
      ⟨only_fixed (by decide) σ, fun h ↦ by simp [h, IsRMinusAssociatedCyclePerm]⟩
    rw [cycles, circularRMinusPermEGF_eq x 1 (by decide)]
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty,
      add_zero]
    ext n; rw [coeff_permExcedanceCycleEGF]
    simp [Finset.sum_filter, hfilter, coeff_exp, excedanceCount, Algebra.smul_def]
  · exact (exp_circularRMinusPermEGF_eq_rMinusAssociatedPermEGF x _ (by omega)).symm

private lemma cycles_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (P : ℕ → Prop) [DecidablePred P] : MvPowerSeries.constantCoeff (cycles x P) = 0 := by
  rw [← constantCoeff_eq, ← coeff_zero_eq_constantCoeff, cycles, coeff_permExcedanceCycleEGF]; simp

/-- **Increasing the maximum allowed cycle length by one.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x\in R$, and work in $R[[u]]$. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (points $i$ with $\sigma(i)>i$) and give it weight
$x^{e(\sigma)}$. For $r\ge0$ let $A_r(u)=\sum_{n\ge0}\frac{u^n}{n!}\sum_\sigma x^{e(\sigma)}$, the
inner sum over the permutations of $n$ points all of whose cycles, fixed points included, have
length at most $r$; the empty permutation contributes $1$, so $A_0=1$. Let
$C_{r+1}(u)=\frac{u^{r+1}}{(r+1)!}\sum_\sigma x^{e(\sigma)}$, the inner sum over the permutations of
$r+1$ points that consist of a single cycle. Then $A_{r+1}=A_r\cdot\exp C_{r+1}$.

Source: I.-N. M. Rakotoson and F. Rakotondrajao, *Associated Stirling Eulerian Numbers and Their
q-Analogues*, [Corollary 12, (15), p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=8),
identify the logarithm at a fixed bound $r\ge2$. The successive-bound formula, including the
initial bounds zero and one, is derived here. -/
public theorem boundedPermEGF_succ_eq_mul {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (r : ℕ) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm (r + 1)) x 1 =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 *
        subst (permExcedanceCycleEGF (fun n σ ↦ (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = r + 1)
          x 1) (exp R) := by
  have split : cycles x (· ≤ r + 1) = cycles x (· ≤ r) + cycles x (· = r + 1) := by
    ext n; rw [map_add]; simp only [cycles, coeff_permExcedanceCycleEGF]
    rcases lt_trichotomy n (r + 1) with h | rfl | h
    · simp [h.le, h.ne, Nat.le_of_lt_succ h]
    · simp
    · simp [h.not_ge, h.ne', show ¬n ≤ r by omega]
  rw [bounded_exp x (r + 1), bounded_exp x r, split]
  exact (MvPowerSeries.expOfConstantCoeffZero_eq_subst _ _).symm.trans <|
    (MvPowerSeries.expOfConstantCoeffZero_add (cycles_zero x (· ≤ r))
      (cycles_zero x (· = r + 1))).trans (by rw [MvPowerSeries.expOfConstantCoeffZero_eq_subst,
        MvPowerSeries.expOfConstantCoeffZero_eq_subst])

end MetaMathlibExt
