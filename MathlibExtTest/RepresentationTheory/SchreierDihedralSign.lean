/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferShortComplex
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.InnerConjugationLowDegree
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.ZMod.Basic

/-!
# **A nontrivial sign-action transfer in the dihedral group of order six**

Let \(G=D_3\), \(H=\langle r\rangle\), and \(T=\{1,s\}\).
On \(A=\mathbf Z/3\mathbf Z\), rotations act as \(+1\) and reflections
as \(-1\). The norm \(N_T\) is zero, but the subgroup character
\(c(r^i)=i\) transfers to a cocycle with value \(2\ne0\) at \(r\).
That value detects a nonzero native corestriction class, since every
target coboundary vanishes at the rotation.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep groupCohomology DihedralGroup

namespace SchreierDihedralSign

abbrev G := DihedralGroup 3

/-- **The orientation homomorphism.** A rotation maps to \(1\) and a
reflection to \(-1\) in \((\mathbf Z/3\mathbf Z)^\times\).

Source: derived here.
-/
def orientation : G →* (ZMod 3)ˣ where
  toFun
    | r _ => 1
    | sr _ => -1
  map_one' := rfl
  map_mul' := by
    rintro (a | a) (b | b) <;> simp

/-- **The sign coefficient representation.** The native representation
of units on \(\mathbf Z/3\mathbf Z\), composed with orientation,
gives the actual sign action of \(D_3\).

Source: derived here.
-/
def A : Rep (ZMod 3) G :=
  Rep.of ((Representation.ofDistribMulAction (ZMod 3) (ZMod 3)ˣ (ZMod 3)).comp orientation)

/-- **Rotations act trivially on the coefficient.** For \(i,x\in\mathbf
Z/3\mathbf Z\), \(r^i x=x\).

Source: derived here.
-/
theorem rotation_action (i : ZMod 3) (x : A) : A.ρ (r i) x = x := by
  change (1 : (ZMod 3)ˣ) • x = x
  exact one_smul _ x

/-- **Reflections act by negation.** For \(i,x\in\mathbf Z/3\mathbf Z\),
\((sr^i)x=-x\).

Source: derived here.
-/
theorem reflection_action (i : ZMod 3) (x : A) : A.ρ (sr i) x = -x := by
  change (-1 : (ZMod 3)ˣ) • x = -x
  simp

/-- **The coefficient action is nontrivial.** The reflection sends
\(1\) to \(-1=2\ne1\).

Source: derived here.
-/
theorem reflection_nontrivial : A.ρ (sr 0) (1 : A) ≠ 1 := by
  rw [reflection_action]
  decide

/-- **The rotation subgroup.** The actual subgroup \(H\) consists of
the three rotations \(r^i\).

Source: derived here.
-/
def H : Subgroup G where
  carrier := {g | match g with | r _ => True | sr _ => False}
  one_mem' := True.intro
  mul_mem' := by
    rintro (a | a) (b | b) ha hb <;> simp_all
  inv_mem' := by
    rintro (a | a) ha <;> simp_all

instance : DecidablePred (· ∈ H) := by
  intro g
  cases g <;> infer_instance

/-- **The two genuine right-coset representatives.** For the rotation
subgroup \(H\le D_3\), the set \(T=\{1,s\}\) is a right transversal.

Source: derived here.
-/
def T : H.RightTransversal := by
  refine ⟨{g | g = 1 ∨ g = sr 0}, ?_⟩
  decide

def tOne : (T : Set G) := ⟨1, Or.inl rfl⟩
def tS : (T : Set G) := ⟨sr 0, Or.inr rfl⟩
def hR : H := ⟨r 1, True.intro⟩
def hRInv : H := ⟨r (-1), True.intro⟩

local instance : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) T.2.finite_right
local instance : DecidableRel (QuotientGroup.rightRel H) := Classical.decRel _

/-- **The transversal sum has exactly two terms.** Its native finite
enumeration is \(\{1,s\}\).

Source: derived here.
-/
theorem transversal_univ : (Finset.univ : Finset (T : Set G)) = {tOne, tS} := by
  classical
  ext t
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases t.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- **The sign-action norm cancels.** For every \(x\in A\),
\(N_T(x)=x-x=0\).

Source: derived here.
-/
theorem norm_zero (x : A) : corestrictionZero A T x = 0 := by
  classical
  rw [corestrictionZero_apply, transversal_univ]
  simp [tOne, tS, reflection_action, inv_sr]

/-- **The rotation character.** The actual subgroup cochain is
\(c(r^i)=i\) in \(A=\mathbf Z/3\mathbf Z\).

Source: derived here.
-/
def character : H → A := fun h => match (h : G) with | r i => i | sr _ => 0

/-- **The rotation character is a cocycle.** The restricted sign action
is trivial and \(c(r^{i+j})=c(r^i)+c(r^j)\).

Source: derived here.
-/
def characterCocycle : cocycles₁ (res H.subtype A) := by
  refine ⟨character, ?_⟩
  rw [mem_cocycles₁_iff]
  decide

/-- **The identity-representative factor at the rotation.** The
decomposition \(1\cdot r=r\cdot1\) has factor \(r\) and representative
\(1\).

Source: derived here.
-/
theorem first_rotation_step :
    (T.schreierFactor tOne (r 1), T.schreierRep tOne (r 1)) = (hR, tOne) := by
  apply T.2.1
  rw [T.schreierFactor_mul_schreierRep]
  decide

/-- **The reflection-representative factor at the rotation.** The
decomposition \(sr=r^{-1}s\) has factor \(r^{-1}\) and representative
\(s\).

Source: derived here.
-/
theorem second_rotation_step :
    (T.schreierFactor tS (r 1), T.schreierRep tS (r 1)) = (hRInv, tS) := by
  apply T.2.1
  rw [T.schreierFactor_mul_schreierRep]
  decide

/-- **The transferred character is nonzero at the rotation.** Its value
is \(c(r)-c(r^{-1})=1-2=2\) in \(\mathbf Z/3\mathbf Z\).

Source: derived here.
-/
theorem transfer_rotation : corestrictionCochainOne A T character (r 1) = 2 := by
  classical
  have h₁ : T.schreierFactor tOne (r 1) = hR := congrArg Prod.fst first_rotation_step
  have h₂ : T.schreierFactor tS (r 1) = hRInv := congrArg Prod.fst second_rotation_step
  rw [corestrictionCochainOne_apply, transversal_univ]
  simp [tOne, tS, h₁, h₂, character, hR, hRInv, reflection_action, inv_sr]

/-- **Native corestriction is nonzero on the original character class.**
Every target coboundary vanishes at \(r\), while the transferred
cocycle has value \(2\ne0\) there.

Source: derived here.
-/
theorem cor_character_ne_zero : cor H A 1 (H1π (res H.subtype A) characterCocycle) ≠ 0 := by
  intro h
  rw [cor_H1π_rightTransversal A T] at h
  have hb := (H1π_eq_zero_iff (corestrictionCocyclesOne A T characterCocycle)).1 h
  rcases hb with ⟨x, hx⟩
  have hv := congrFun hx (r 1)
  change A.ρ (r 1) x - x = corestrictionCochainOne A T character (r 1) at hv
  rw [rotation_action, sub_self, transfer_rotation] at hv
  exact (by decide : (0 : ZMod 3) ≠ 2) hv

/-- **The actual native short-complex homology map retains the same sign
corestriction.** The existing degree-one homology charts \(\eta_H,\eta_G\)
satisfy \(\eta_H;H^1(\mathcal T_T)=\operatorname{cor}_H^G;\eta_G\)
for the actual sign-action coefficient module.

Source: derived here.
-/
theorem native_homology_sign_compare :
    (H1Iso (res H.subtype A)).hom ≫
        ShortComplex.leftHomologyMap' (schreierTransferShortComplexH1 A T)
          (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH1 A).moduleCatLeftHomologyData = cor H A 1 ≫ (H1Iso A).hom :=
  schreierTransferShortComplexH1_homology A T

/-- **Reflection conjugation changes the rotation coordinate.** In the
actual order-six group, \(srs^{-1}=r^{-1}\ne r\).

Source: derived here.
-/
theorem reflection_conjugation_rotation : (MulAut.conj (sr (0 : ZMod 3))) (r 1) = r (-1) := by
  decide

/-- **The conjugation coefficient is nonidentity.** The actual
intertwiner for \(s\) sends \(1\) to \(-1=2\ne1\).

Source: derived here.
-/
theorem reflection_conjugation_coefficient :
    (innerConjugationCoefficient A (sr (0 : ZMod 3))).hom (1 : A) = -1 := by
  rw [innerConjugationCoefficient_apply, inv_sr, reflection_action]

/-- **The two nonidentity structural maps fix the nonzero transfer class.**
Reflection conjugation together with the sign coefficient intertwiner
acts as the identity on the original nonzero native corestriction class:
\((\mathrm{conj}_s,\psi_s)_*(\operatorname{cor}([c]))
=\operatorname{cor}([c])\ne0\).

Source: derived here.
-/
theorem reflection_conjugation_cor_class :
    map (MulAut.conj (sr (0 : ZMod 3))).toMonoidHom
        (innerConjugationCoefficient A (sr (0 : ZMod 3))) 1
        (cor H A 1 (H1π (res H.subtype A) characterCocycle)) =
      cor H A 1 (H1π (res H.subtype A) characterCocycle) := by
  rw [map_innerConjugation_H1]
  rfl

end SchreierDihedralSign
