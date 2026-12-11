/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.RepresentationTheory.TateShapiroWanted
import all WantedExt.RepresentationTheory.TateShapiroWanted

@[expose] public noncomputable section

universe u

namespace MathlibExt.RepresentationTheory.TateRestrictionCorestrictionWanted

open CategoryTheory

open Classical in
/-- **Restriction and corestriction on Tate cohomology.** For a commutative ring `k`, a finite
group `G` and a subgroup `H`, in every integer degree there are `k`-linear maps, natural in
the `G`-representation `A`, between its Tate cohomology and that of `Rep.res H.subtype A`.
Restriction is induced by the unit of `Rep.resCoindAdjunction`, followed by Shapiro;
corestriction is inverse Shapiro followed by the map induced by the counit of
`Rep.coindResAdjunction`. The natural transformations take values in `ModuleCat k`, so their
components are `k`-linear. The existential `hsh` asserts the prerequisite's statement and
selects its compatible Shapiro family; the prerequisite is not assumed as a hypothesis.

Sources: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §3, p. 79,
Examples 1.27(b) and 1.29, pp. 69–70, https://www.jmilne.org/math/CourseNotes/CFT.pdf;
J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition, version 2.3 (May 2020), Chapter I, §6, pp. 63–64,
https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/. -/
public theorem_wanted restriction_corestriction (k G : Type u) [CommRing k] [Group G]
    [Fintype G] (H : Subgroup G) :
    ∃ hsh : ProofWanted.Stmt (TateShapiroWanted.shapiro k G H),
      ∃ res : ∀ n : ℤ, tateCohomologyFunctor (R := k) (G := G) n ⟶
          Rep.resFunctor.{u} H.subtype ⋙ tateCohomologyFunctor (R := k) (G := H) n,
        ∃ cor : ∀ n : ℤ,
            Rep.resFunctor.{u} H.subtype ⋙ tateCohomologyFunctor (R := k) (G := H) n ⟶
              tateCohomologyFunctor (R := k) (G := G) n,
          ∀ (n : ℤ) (A : Rep.{u} k G),
            (res n).app A =
                (tateCohomologyFunctor (R := k) (G := G) n).map
                    ((Rep.resCoindAdjunction k H.subtype).unit.app A) ≫
                  ((hsh.choose n).app (Rep.res H.subtype A)).hom ∧
              (cor n).app A =
                ((hsh.choose n).app (Rep.res H.subtype A)).inv ≫
                  (tateCohomologyFunctor (R := k) (G := G) n).map
                    ((Rep.coindResAdjunction k H).counit.app A)

end MathlibExt.RepresentationTheory.TateRestrictionCorestrictionWanted
