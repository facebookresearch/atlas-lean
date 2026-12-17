/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.BoundedCycleMarker
-- The layer and marking arguments work for any decidable condition on cycle length.
import all MathlibExt.Combinatorics.Enumerative.BoundedCycleLayers
import all MathlibExt.Combinatorics.Enumerative.BoundedCycleMarker
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq

/-!
# Permutations with cycle lengths in a finite set

In the one-cycle series, the coefficient at degree $n$ is zero unless $n$ is allowed.
When $n$ is allowed it is exactly the contribution of a circular permutation of size $n$.
Summing these monomials and then marking the number of cycles gives the exponential formula
of [Rakotoson and Rakotondrajao, Theorem 65, equation (61),
p. 28](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=28).
-/

namespace MetaMathlibExt.AllowedCycleLengths

open Finset Equiv PowerSeries BoundedCycleLayers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private noncomputable abbrev oneLength (x : R) (r : ℕ) :=
  C (((r.factorial : ℚ)⁻¹) • (x * ∑ σ : Perm (Fin (r - 1)), x ^ excedanceCount _ σ)) * X ^ r

private lemma atoms (x : R) (S : Finset ℕ) (hs : ∀ r ∈ S, 2 ≤ r) :
    atom x (· ∈ S) = ∑ r ∈ S, oneLength x r := by
  apply PowerSeries.ext; intro n
  rw [map_sum]; simp only [oneLength, coeff_C_mul_X_pow, sum_ite_eq]
  by_cases hn : n ∈ S
  · have e := congrArg (coeff n) (circularRCyclePermEGF_eq x n (hs n hn))
    simp only [coeff_permExcedanceCycleEGF, and_true, coeff_C_mul_X_pow, ite_true] at e
    simpa only [atom, coeff_permExcedanceCycleEGF, hn, and_true, ite_true] using e
  · simp [atom, coeff_permExcedanceCycleEGF, hn]

private lemma formula (x q : R) (S : Finset ℕ) (hs : ∀ r ∈ S, 2 ≤ r) :
    permExcedanceCycleEGF (fun _ σ => allowed (· ∈ S) σ) x q =
      subst (C q * ∑ r ∈ S, oneLength x r) (exp R) := by
  rw [← atoms x S hs]
  apply CycleMarker.mark_layers _ _ _ _
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_permExcedanceCycleEGF]; simp
  · exact divided_power x (· ∈ S)

end MetaMathlibExt.AllowedCycleLengths

namespace MetaMathlibExt

/-- **Permutations with all cycle lengths in a prescribed set.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$, and let $\mathcal{R}$ be a finite set of integers, each at
least $2$. For a permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices $i$
with $\sigma(i) > i$) and $c(\sigma)$ its number of cycles, fixed points included, and for
$j \ge 0$ let $A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over all permutations $\sigma$ of
$j$ objects. Then in $R[[u]]$
$\sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n! =
\exp\big(q x \sum_{r \in \mathcal{R}} A_{r-1}(x)\,u^r/r!\big)$, where the inner sum on the left
runs over the permutations $\sigma$ of $n$ objects all of whose cycles, fixed points included,
have length in $\mathcal{R}$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 65 (`jis-2025-25.5.7-thm-65`). -/
public theorem cycleLengthsInEGF_q_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (ℛ : Finset ℕ) (hℛ : ∀ r ∈ ℛ, 2 ≤ r) :
    permExcedanceCycleEGF
        (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈ ℛ) x q =
      PowerSeries.subst
        (PowerSeries.C q * ∑ r ∈ ℛ,
          PowerSeries.C (((r.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
            PowerSeries.X ^ r)
        (PowerSeries.exp R) :=
  AllowedCycleLengths.formula x q ℛ hℛ

end MetaMathlibExt
