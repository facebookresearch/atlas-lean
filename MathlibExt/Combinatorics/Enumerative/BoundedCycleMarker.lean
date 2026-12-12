/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.BoundedCycleLayers
-- A permutation on n labels has at most n cycles, including singleton cycles.
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq

/-!
# Marking the cycles of a permutation with bounded cycle lengths

At each degree, partition the permutations by their cycle counts. Multiplying the layer with
$k$ cycles by $q^k$ and summing recovers the marked series; the sum has no terms past $k=n$
at degree $n$. See [Rakotoson and Rakotondrajao, Theorem 15 and Corollary 16, equations
(18)–(19), pp. 9–10](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=9).
-/

namespace MetaMathlibExt.CycleMarker

open Finset PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma mark_layers (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)]
    (x q : R) (B : PowerSeries R) (hb : constantCoeff B = 0)
    (h : ∀ k, permExcedanceCycleEGF (fun n σ => P n σ ∧ cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • B ^ k) :
    permExcedanceCycleEGF P x q = subst (C q * B) (exp R) := by
  classical
  ext n
  let s := univ.filter (P n)
  let w (k : ℕ) := ∑ σ ∈ s.filter (fun σ => cycleQuotientCount σ = k),
    x ^ excedanceCount n σ * q ^ cycleQuotientCount σ
  have term (k : ℕ) : coeff k (exp R) • coeff n ((C q * B) ^ k) =
      ((n.factorial : ℚ)⁻¹) • w k := by
    have hl := congrArg (coeff n) (h k)
    simp only [coeff_permExcedanceCycleEGF, one_pow, mul_one, coeff_smul] at hl
    have hw : w k = q ^ k * ∑ σ ∈ univ.filter (fun σ => P n σ ∧ cycleQuotientCount σ = k),
        x ^ excedanceCount n σ := by
      unfold w s
      rw [mul_sum, filter_filter]; apply sum_congr rfl; intro σ hσ
      rw [(mem_filter.mp hσ).2.2, mul_comm]
    rw [hw, mul_pow, ← map_pow, coeff_C_mul, coeff_exp, one_div]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply] at hl ⊢
    linear_combination -(q ^ k) * hl
  have hs : HasSubst (C q * B) := .of_constantCoeff_zero' (by simp [hb])
  rw [coeff_subst' hs]; simp_rw [term]
  have finite_support : Function.support (fun k => ((n.factorial : ℚ)⁻¹) • w k) ⊆
      (range (n + 1) : Set ℕ) := by
    intro k hk; by_contra hout
    have hn : n < k := by simpa [Nat.succ_le_iff] using hout
    have empty : s.filter (fun σ => cycleQuotientCount σ = k) = ∅ := by
      exact filter_false_of_mem fun σ _ he => (cycleQuotientCount_le n σ).not_gt (he ▸ hn)
    exact hk (by simp [w, empty])
  rw [finsum_eq_sum_of_support_subset _ finite_support, ← smul_sum, coeff_permExcedanceCycleEGF]
  congr 1
  exact (sum_fiberwise_of_maps_to (s := s) (t := range (n + 1)) (g := cycleQuotientCount)
    (fun σ _ => mem_range.mpr (Nat.lt_succ_of_le (cycleQuotientCount_le n σ)))
    (fun σ => x ^ excedanceCount n σ * q ^ cycleQuotientCount σ)).symm

end MetaMathlibExt.CycleMarker

namespace MetaMathlibExt

open CycleMarker in
/-- **Cycle-counting generating function for cycle lengths at most r.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, let $x, q \in R$ and let $r \ge 2$. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (the $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its
number of cycles, fixed points included, and for $j \ge 1$ let
$A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over the permutations $\sigma$ of
$\{1, \dots, j\}$. Then, as formal power series in $u$ over $R$,
$$\sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} =
\exp\Bigl(q\Bigl(u + x \sum_{j=1}^{r-1} A_j(x) \frac{u^{j+1}}{(j+1)!}\Bigr)\Bigr),$$
where the inner sum on the left runs over the permutations $\sigma$ of $\{1, \dots, n\}$ all of
whose cycles have length at most $r$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 15 (`jis-2025-25.5.7-thm-15`). -/
public theorem rMinusAssociatedPermEGF_q_eq_exp {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q =
      PowerSeries.subst
        (PowerSeries.C q * (PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
            PowerSeries.X ^ (j + 1)))
        (PowerSeries.exp R) := by
  apply mark_layers (IsRMinusAssociatedCyclePerm r) x q _ (by simp)
  intro k; exact (rMinusAssociatedPermEGF_cycleCount_eq x r k hr).2

open CycleMarker in
/-- **Cycle lengths at most r: the q-analogue is a q-th power.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, let $x, q \in R$ and let $r \ge 2$. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (the $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its
number of cycles, fixed points included, and for $t \in R$ let
$$F_t(u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} t^{c(\sigma)},$$
where the inner sum runs over the permutations $\sigma$ of $\{1, \dots, n\}$ all of whose cycles
have length at most $r$. If $L$ is a formal power series in $u$ over $R$ with constant term $0$
and $\exp(L) = F_1(u)$, then $F_q(u) = \exp(qL)$. This is the identity $F_q = F_1^{\,q}$ with the
power read as $\exp(q \ln F_1)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 16 (`jis-2025-25.5.7-cor-16`). -/
public theorem rMinusAssociatedPermEGF_q_eq_pow {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (r : ℕ) (hr : 2 ≤ r) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q =
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  exact mark_layers (IsRMinusAssociatedCyclePerm r) x q L hL0
    (fun k => (rMinusAssociatedPermEGF_cycleCount_eq x r k hr).1 L hL0 hL)

end MetaMathlibExt
