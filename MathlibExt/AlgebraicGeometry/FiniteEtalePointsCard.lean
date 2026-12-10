/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteEtaleGroupSepClosed
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The number of points of a finite étale scheme over a separably closed field

Let `F` be a finite étale scheme over a separably closed field `k`.

* `AlgebraicGeometry.Scheme.natCard_finiteEtalePoints_eq_finrank`: the prime spectrum
  `finiteEtalePoints F` of the ring of global sections of `F` has as many elements as the dimension
  of that ring over `k`;
* `AlgebraicGeometry.Scheme.natCard_points_eq_finrank`: so the number of `k`-points of `F`, the
  sections `𝟙_ (Over (Spec k)) ⟶ F` of its structure morphism, is the dimension of its ring of
  global sections over `k`.

Both use the `k`-algebra structure `F.hom.sectionsAlgebra ⊤` on the global sections. For the
kernel `A[n]` of multiplication by `n` on an abelian variety `A` of dimension `g`, with `n` not
divisible by the characteristic, this gives `|A_n(k)| = n ^ (2 * g)` from the rank of `A[n]`.

Reference: J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Chapter I, Remark 7.3, p. 34;
the Stacks project, Morphisms of Schemes, Lemma 29.37.7 (Tag 02GL), and Étale Cohomology,
Proposition 59.26.2 (1) (Tag 03PC), for étale schemes over a field.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] [IsSepClosed k] (F : Over (Spec (.of k)))
  [IsFinite F.hom] [Etale F.hom]

/-- For a finite étale scheme `F` over a separably closed field `k`, the prime spectrum
`finiteEtalePoints F` of its ring of global sections has as many elements as the dimension of that
ring over `k`, for the `k`-algebra structure `F.hom.sectionsAlgebra ⊤`. -/
lemma natCard_finiteEtalePoints_eq_finrank :
    letI := F.hom.sectionsAlgebra ⊤
    Nat.card (finiteEtalePoints F) = Module.finrank k Γ(F.left, ⊤) := by
  let _ := F.hom.sectionsAlgebra ⊤
  have := Fintype.ofFinite (finiteEtalePoints F)
  rw [(finiteEtaleSectionsEquivPi F).toLinearEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **The number of points of a finite étale scheme over a separably closed field.** For a finite
étale scheme `F` over a separably closed field `k`, the number of `k`-points of `F`, the sections
`𝟙_ (Over (Spec k)) ⟶ F` of its structure morphism, is the dimension over `k` of its ring of global
sections, for the `k`-algebra structure `F.hom.sectionsAlgebra ⊤`. (J. S. Milne, *Abelian
Varieties*, version 2.00, Chapter I, Remark 7.3, p. 34; the Stacks project, Morphisms of Schemes,
Lemma 29.37.7, Tag 02GL.) -/
theorem natCard_points_eq_finrank :
    letI := F.hom.sectionsAlgebra ⊤
    Nat.card (𝟙_ (Over (Spec (.of k))) ⟶ F) = Module.finrank k Γ(F.left, ⊤) := by
  rw [← Nat.card_congr (pointsEquivOfIsoConstant (finiteEtaleIsoConstant F))]
  exact natCard_finiteEtalePoints_eq_finrank F

end AlgebraicGeometry.Scheme
