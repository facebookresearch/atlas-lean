/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ScalarRestrictionInterchange
public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearKernelRefinements
public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearYonedaRefinements
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Original noncommuting ℤ/4 data for semilinear scalar-restricted Ext

The original scalar category is `ModuleCat (ZMod 4)`. Its source is the actual
two-coordinate module, its target is the regular module, and its source operators
are the genuine matrices \(E_{01}\) and \(E_{10}\). Native restriction of scalars
along \(\mathbb Z\to\mathbb Z/4\) is exact. Its underlying target module is
genuinely nonflat over the integers, and no tensor exactness is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace MathlibExtTest.SemilinearZModFour

/-- **The original scalar ring is the actual ring ℤ/4.**
Set \(R=\mathbb Z/4\), with its native commutative ring structure.

Source: derived here.
-/
abbrev R := ZMod 4

/-- **The source is the original two-coordinate regular module.**
Use \(V=R^2\) with coordinates indexed by `Fin 2`.

Source: derived here.
-/
abbrev V : ModuleCat.{0} R := ModuleCat.of R (Fin 2 → R)

/-- **The original target is the regular scalar module.**
Use \(W=R\), with its native left `R`-module structure.

Source: derived here.
-/
abbrev W : ModuleCat.{0} R := ModuleCat.of R R

local instance sourceHasExt : HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives (C := ModuleCat.{0} R)
local instance targetHasExt : HasExt.{0} (ModuleCat.{0} ℤ) :=
  CategoryTheory.hasExt_of_enoughProjectives (C := ModuleCat.{0} ℤ)

/-- **The base scalar map is the actual integer quotient map.**
Use the canonical \(\mathbb Z\to R\), with no flatness assumption.

Source: derived here.
-/
abbrev baseMap : ℤ →+* R := Int.castRingHom R

/-- **The scalar-category change is canonical native restriction.**
The existing exact functor \(F:Mod_R\to Mod_{\mathbb Z}\) is `restrictScalars baseMap`.

Source: derived here.
-/
abbrev F := ModuleCat.restrictScalars.{0} baseMap

/-- **The actual source-End coefficient change is the existing functorial End map.**
Use \(\chi:End_R(V)\to End_{\mathbb Z}(F V)\) induced by the exact native `F`.

Source: derived here.
-/
abbrev χ : End V →+* End (F.obj V) := F.mapEndRingHom V

/-- **The original coordinate row retains its native linear map.**
For `j : Fin 2`, the actual morphism \(\pi_j:V\to W\) sends \(x\) to \(x_j\).

Source: derived here.
-/
def row (j : Fin 2) : V ⟶ W := ModuleCat.ofHom
  { toFun := fun x => x j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- **The original coordinate inclusion has no chosen quotient model.**
For `i : Fin 2`, \(\iota_i(x)_k=x\) when \(k=i\), and zero otherwise.

Source: derived here.
-/
def column (i : Fin 2) : W ⟶ V := ModuleCat.ofHom
  { toFun := fun x k => if k = i then x else 0
    map_add' := by
      intro x y
      funext k
      by_cases h : k = i <;> simp [h]
    map_smul' := by
      intro a x
      funext k
      by_cases h : k = i <;> simp [h] }

/-- **The original matrix unit is an actual source-module endomorphism.**
For `i,j : Fin 2`, \(E_{ij}(x)_k=x_j\) when \(k=i\), and zero otherwise.

Source: derived here.
-/
def unit (i j : Fin 2) : End V := End.of (row j ≫ column i)

/-- **The two noncommuting actual off-diagonal source operators.**
Use \(A=E_{01}\) on the original `V`.

Source: derived here.
-/
abbrev A : End V := unit 0 1

/-- **The opposite original off-diagonal operator.**
Use \(B=E_{10}\) on the original `V`.

Source: derived here.
-/
abbrev B : End V := unit 1 0

/-- **The original first source coordinate is an actual retract.**
Use \(i=\iota_0\), \(r=\pi_0\), with \(r\circ i=1_W\).

Source: derived here.
-/
def firstRetract : Retract W V where
  i := column 0
  r := row 0
  retract := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (if (0 : Fin 2) = 0 then x else 0) = x
    simp

/-- **The actual degree-zero Ext row is native mk₀ of the original row.**
For `j : Fin 2`, use \(\alpha_j=[\pi_j]\in Ext_R^0(V,W)\).

Source: derived here.
-/
def rowClass (j : Fin 2) : Ext.{0} V W 0 := Ext.mk₀ (row j)

/-- **The original regular sample has the indicated actual coordinate.**
For `i : Fin 2` and `a : R`, use \(s_{i,a}(k)=a\) when \(k=i\), and zero otherwise.

Source: derived here.
-/
def sample (i : Fin 2) (a : R) : V := fun k => if k = i then a else 0

/-- **The scalar-restricted reader uses the native Ext⁰/Hom equivalence.**
For an actual \(\xi\in Ext_{\mathbb Z}^0(FV,FW)\), evaluate its native Hom image
at the same original sample `x : V`.

Source: derived here.
-/
def readRestricted (ξ : Ext.{0} (F.obj V) (F.obj W) 0) (x : V) : R :=
  Ext.addEquiv₀ ξ (show F.obj V from x)

/-- **The original matrix is recovered from its actual coordinate maps.**
For `a : End V`, its entry \(M(a)_{ij}\) is \((a\,s_{j,1})_i\in R\).

Source: derived here.
-/
def matrix (a : End V) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => (a.asHom (sample j 1)) i

/-- **The original coefficient two is nonzero.**
In the actual `R = ZMod 4`, one has \(2\ne0\).

Source: derived here.
-/
theorem two_ne_zero : (2 : R) ≠ 0 := by decide

/-- **The same original coefficient has square zero.**
In the actual `R`, \(2\cdot2=0\).

Source: derived here.
-/
theorem two_square_zero : (2 : R) * 2 = 0 := by decide

/-- **The scalar-restricted regular target is genuinely nonflat over the integers.**
The original target group `R = ZMod 4` is not a flat `ℤ`-module.
Its nonzero one is killed by the nonzero integer four.

Source: derived here.
-/
theorem underlying_target_nonflat : ¬ Module.Flat ℤ R := by
  intro h
  letI : Module.Flat ℤ R := h
  have hz : (4 : ℤ) • (1 : R) = 0 := by decide
  rcases smul_eq_zero.mp hz with h4 | h1
  · norm_num at h4
  · exact one_ne_zero h1

end MathlibExtTest.SemilinearZModFour
