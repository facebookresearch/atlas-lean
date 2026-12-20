/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExtTest.RepresentationTheory.SchreierOrderFourTransfer
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferNaturality
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferTower

/-!
# **A nonidentity coefficient map on the existing order-four transfer model**

Use the published \(G=\mathbf Z/4\mathbf Z\), \(H=\{0,2\}\),
\(T=\{0,1\}\), and trivial integral coefficient module
\(A=\mathbf Z/4\mathbf Z\). The coefficient morphism \(\phi=2\cdot1_A\)
is nonzero, is not the identity, and kills the nonzero vector \(2\).
Its norm and transfer squares commute by the general coefficient API.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep groupCohomology SchreierOrderFour SchreierOrderFourTransfer

namespace SchreierCoefficientTwo

/-- **The coefficient-two morphism.** The endomorphism of the existing
trivial integral representation is \(\phi=2\cdot1_A\).

Source: derived here.
-/
def coefficientTwo : A ⟶ A := 2 • 𝟙 A

/-- **Coefficient-two is doubling.** For every \(x\in A\),
\(\phi(x)=x+x\).

Source: derived here.
-/
theorem coefficientTwo_apply (x : A) : coefficientTwo.hom x = x + x := by
  simp [coefficientTwo, two_nsmul]

/-- **The coefficient map is nonzero.** The vector \(1\) maps to
\(2\ne0\) in \(A=\mathbf Z/4\mathbf Z\).

Source: derived here.
-/
theorem coefficientTwo_ne_zero : coefficientTwo ≠ 0 := by
  intro h
  have hv := congrArg (fun f : A ⟶ A => f.hom (1 : A)) h
  rw [coefficientTwo_apply] at hv
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) hv

/-- **The coefficient map is not the identity.** Its value at \(1\)
is \(2\), whereas the identity has value \(1\).

Source: derived here.
-/
theorem coefficientTwo_ne_id : coefficientTwo ≠ 𝟙 A := by
  intro h
  have hv := congrArg (fun f : A ⟶ A => f.hom (1 : A)) h
  rw [coefficientTwo_apply] at hv
  exact (by decide : (1 : ZMod 4) + 1 ≠ 1) hv

/-- **The coefficient map has a nonzero kernel vector.** In \(A\),
\(2\ne0\) but \(\phi(2)=2+2=0\).

Source: derived here.
-/
theorem coefficientTwo_kills_two : coefficientTwo.hom (2 : A) = 0 := by
  rw [coefficientTwo_apply]
  decide

/-- **The norm square commutes at the original vector.** The two
routes \(\phi(N_T(1))\) and \(N_T(\phi(1))\) agree.

Source: derived here.
-/
theorem norm_square :
    coefficientTwo.hom (corestrictionZero A T (1 : A)) =
      corestrictionZero A T (coefficientTwo.hom (1 : A)) :=
  corestrictionZero_coefficient coefficientTwo T 1

/-- **Both norm routes are zero.** The original norm is \(N_T(1)=2\),
so coefficient-two sends it to \(0\).

Source: derived here.
-/
theorem norm_square_value_zero :
    coefficientTwo.hom (corestrictionZero A T (1 : A)) = 0 := by
  rw [norm_one, coefficientTwo_kills_two]

/-- **The one-cochain square commutes on the actual nonzero character.**
For the subgroup character \(c(0)=0,c(2)=2\),
\(\phi(L_T^1(c)(u))=L_T^1(\phi\circ c)(u)\).

Source: derived here.
-/
theorem transfer_square :
    coefficientTwo.hom (corestrictionCochainOne A T character u) =
      corestrictionCochainOne A T (fun h => coefficientTwo.hom (character h)) u :=
  corestrictionCochainOne_coefficient coefficientTwo T character u

/-- **Both one-cochain routes kill the nonzero transferred value.** The
original generator value is \(2\), and \(\phi(2)=0\).

Source: derived here.
-/
theorem transfer_square_value_zero :
    coefficientTwo.hom (corestrictionCochainOne A T character u) = 0 := by
  rw [transfer_generator, coefficientTwo_kills_two]

/-- **The native coinduced cocycle square uses coefficient two.** Let
\(G=\mathbf Z/4\mathbf Z\), \(H=\{0,2\}\), \(T=\{0,1\}\),
\(A=\mathbf Z/4\mathbf Z\) with trivial integral action, and
\(\phi=2\,1_A\). For the original character \(c(0)=0,c(2)=2\),
\[
\operatorname{Coind}(\phi)_*(\widetilde c)=
\widetilde{(\phi|_H)_*c}.
\]
The maps on cocycles are the native coefficient maps before taking classes.

Source: derived here.
-/
theorem coinduced_character_square :
    mapCocycles₁ (MonoidHom.id G)
        (coindMap H.subtype ((resFunctor H.subtype).map coefficientTwo))
        (schreierCoinducedCocycleOne A T characterCocycle) =
      schreierCoinducedCocycleOne A T
        (mapCocycles₁ (MonoidHom.id H)
          ((resFunctor H.subtype).map coefficientTwo) characterCocycle) :=
  schreierCoinducedCocycleOne_coefficient coefficientTwo T characterCocycle

/-- **The existing subgroup tower retains norm composition.** The full
lower transversal \(S\) for \(1\le H\), followed by \(T\), obeys
\(N_{ST}(x)=N_T(N_S(x))\) for the actual coefficient module.

Source: derived here.
-/
theorem concrete_tower_norm (x : A) :
    corestrictionZero A (S.product T) x =
      corestrictionZero A T (corestrictionZero (res H.subtype A) S x) :=
  corestrictionZero_product A S T x

end SchreierCoefficientTwo
