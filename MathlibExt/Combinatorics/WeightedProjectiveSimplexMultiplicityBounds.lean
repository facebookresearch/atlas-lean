/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Multiplicity bounds for IDP reflexive weighted simplices

For strictly increasing positive support weights and positive multiplicities, assume the
expanded simplex is reflexive and has the integer decomposition property. Each multiplicity
before the last is bounded by the quotient of the next weight by its own weight. An earlier
weight that does not divide the last supplies a bound on the last multiplicity. The proof
isolates one term of the necessary remainder sum for each bound. For fewer than two support
weights, both conclusions are vacuous, so no lower bound on the support size is needed.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, pp. 1–59, Corollary 1 and Theorem 7 (pp. 8–9 for the multiplicity bounds).
* Benjamin Braun, Robert Davis, and Liam Solus, *Detecting the integer decomposition property
  and Ehrhart unimodality in reflexive simplices*, Advances in Applied Mathematics 100 (2018),
  pp. 122–142, Section 2.3 (the original necessary condition).
* `MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive` provides
  `idp_reflexive_implies_support_necessary`. The comparison with one summand is also used in
  `finite_idp_reflexive_multiplicities` in
  `MathlibExt.Combinatorics.WeightedProjectiveSimplexFiniteMultiplicity`.
-/

namespace MetaMathlibExt

/-- **Multiplicity bounds for IDP reflexive weighted simplices.** Let $r_1 < r_2 < \dots < r_d$
be positive integers, let $x_1, \dots, x_d$ be positive integers, and let
$q = (r_1^{x_1}, \dots, r_d^{x_d})$ be the weight vector in which each $r_i$ is repeated $x_i$
times. Suppose the weighted projective space simplex $\Delta_{(1,q)}$ is reflexive and has the
integer decomposition property. Then $x_i \le \lfloor r_{i+1} / r_i \rfloor$ for every $i < d$,
and for every $j < d$ with $r_j \nmid r_d$ we have $x_d \le \lfloor r_j / (r_d \bmod r_j) \rfloor$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 7. -/
public theorem idp_reflexive_multiplicity_bounds {d : ℕ} (r x : Fin d → ℕ)
    (hrpos : ∀ i, 1 ≤ r i) (hxpos : ∀ i, 1 ≤ x i) (hrinc : StrictMono r)
    (href : IsReflexive (weightedSimplexList (expandSupport r x)))
    (hidp : HasIDP (weightedSimplexList (expandSupport r x))) :
    (∀ i : Fin d, ∀ h : i.val + 1 < d,
      x i ≤ r ⟨i.val + 1, h⟩ / r i) ∧
    (∀ j : Fin d, ∀ h : j.val + 1 < d,
      let last : Fin d := ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt h) (by omega)⟩
      ¬r j ∣ r last → x last ≤ r j / (r last % r j)) := by
  have summand_le (i j : Fin d) : x i * (r i % r j) ≤ r j := by
    have hvalid := ValidSupport.of_injective (Nat.zero_lt_of_lt i.isLt) hrinc.injective hrpos hxpos
    have hsum := (idp_reflexive_implies_support_necessary r x hvalid href hidp).sum_mod_eq j
    calc
      _ ≤ ∑ k, x k * (r k % r j) :=
        Finset.single_le_sum_of_canonicallyOrdered (f := fun k => x k * (r k % r j))
          (Finset.mem_univ i)
      _ ≤ r j := by omega
  constructor
  · intro i h
    let next : Fin d := ⟨i.val + 1, h⟩
    have hlt : i < next := Nat.lt_succ_self _
    exact (Nat.le_div_iff_mul_le (hrpos i)).2 <| by
      simpa only [Nat.mod_eq_of_lt (hrinc hlt)] using summand_le i next
  · intro j h
    let last : Fin d := ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt h) (by omega)⟩
    change ¬r j ∣ r last → x last ≤ r j / (r last % r j)
    intro hndvd
    have hmod : 0 < r last % r j :=
      Nat.pos_of_ne_zero fun hzero => hndvd (Nat.dvd_iff_mod_eq_zero.mpr hzero)
    exact (Nat.le_div_iff_mul_le hmod).2 (summand_le last j)

end MetaMathlibExt
