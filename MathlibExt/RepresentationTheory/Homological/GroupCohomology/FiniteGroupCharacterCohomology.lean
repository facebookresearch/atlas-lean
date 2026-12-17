/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Character
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteGroupOrderCohomology

/-!
# **Character dimensions of the original group cohomology**

For a finite-dimensional representation \(A\) of a finite group over a field with
invertible group order, the original character average is the field-valued finite rank:
\(|G|^{-1}\sum_g\chi_A(g)=(\operatorname{finrank}_k H^0(G,A):k)\).
The natural finite-rank equality is transported along the actual \(H^0(G,A)\cong A^G\);
the character-average statement takes its image in \(k\). Every positive degree is zero.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Module
open scoped BigOperators

namespace groupCohomology

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G]
  [Invertible (Nat.card G : k)]

/-- **The dimension of the original degree-zero cohomology is the invariant dimension.**
For \(A\), \(\dim_k H^0(G,A)=\dim_k A^G\), by the native linear degree-zero chart.

Source: derived here. -/
theorem finrank_H0_eq_invariants (A : Rep.{u} k G) :
    finrank k (groupCohomology A 0) = finrank k A.ρ.invariants :=
  (H0Iso A).toLinearEquiv.finrank_eq

/-- **Field-valued finite rank of original degree-zero cohomology.**
For finite-dimensional \(A\), the original character average is the cast in \(k\):
\(|G|^{-1}\sum_g\chi_A(g)=(\operatorname{finrank}_k H^0(G,A):k)\).

Source: derived here. -/
theorem card_inv_mul_sum_character_eq_finrank_H0
    (A : Rep.{u} k G) [FiniteDimensional k A] :
    (Nat.card G : k)⁻¹ * ∑ g : G, A.ρ.character g =
      (finrank k (groupCohomology A 0) : k) := by
  rw [finrank_H0_eq_invariants]
  exact A.ρ.card_inv_mul_sum_char_eq_finrank

end groupCohomology
