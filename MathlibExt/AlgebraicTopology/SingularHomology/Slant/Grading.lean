/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Slant.Products
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerGrading
public import MathlibExt.Algebra.Homology.Embedding.UpNatToInt
import Mathlib.Tactic

/-!
# Slant products with integer output degree
-/

public noncomputable section
open CategoryTheory Limits HomologicalComplex ChainComplex.RightSlant
open scoped MonoidalCategory
namespace AlgebraicTopology.SingularSlant
universe u
variable (R : Type u) [CommRing R] (X Y : TopCat.{u})

-- Keep the equation for the integer output index explicit. Thus changing its proof never
-- changes the operation, and a negative degree never selects the ordinary degree-zero group.
def homologyAt (n j : ℕ) (z : ℤ) (e : z = (n : ℤ) - j) :
    (chains R (TopCat.of (X × Y))).homology n ⊗ (cochains (chains R Y)).homology j ⟶
    (singularHomologyIntFunctor (ModuleCat.{u} R) (ModuleCat.of R R) z).obj X :=
  match z, e with
  | .negSucc _, _ => 0
  | .ofNat i, e => by
    change (i : ℤ) = (n : ℤ) - j at e
    obtain rfl : n = j + i := by omega
    exact homologySlant R X Y j i ≫ ((singularHomologyNatToIntIso _ _ i).app X).inv

def cohomologyAt (n j : ℕ) (z : ℤ) (e : z = (n : ℤ) - j) :
    (cochains (chains R (TopCat.of (X × Y)))).homology n ⊗ (chains R Y).homology j ⟶
    ((cochains (chains R X)).extend ComplexShape.embeddingUpNat).homology z :=
  match z, e with
  | .negSucc _, _ => 0
  | .ofNat i, e => by
    change (i : ℤ) = (n : ℤ) - j at e
    obtain rfl : n = i + j := by omega
    exact cohomologySlant R X Y i j ≫ ((homologyFunctorExtendUpNatIso i).app (cochains _)).inv

private lemma cancelIso {A B C : ModuleCat.{u} R} (e : B ≅ C) (f : A ⟶ C) :
    (f ≫ e.inv) ≫ e.hom = f := by simp

lemma homologyAt_ofNat (i j : ℕ) : homologyAt R X Y (j + i) j i (by omega) ≫
    ((singularHomologyNatToIntIso _ _ i).app X).hom = homologySlant R X Y j i := by
  let e := (singularHomologyNatToIntIso (ModuleCat.{u} R) (ModuleCat.of R R) i).app X
  change (homologySlant R X Y j i ≫ e.inv) ≫ e.hom = _
  exact cancelIso R e _

lemma cohomologyAt_ofNat (i j : ℕ) : cohomologyAt R X Y (i + j) j i (by omega) ≫
    ((homologyFunctorExtendUpNatIso i).app (cochains (chains R X))).hom =
    cohomologySlant R X Y i j := by
  let e := (homologyFunctorExtendUpNatIso i).app (cochains (chains R X))
  change (cohomologySlant R X Y i j ≫ e.inv) ≫ e.hom = _
  exact cancelIso R e _

/-- **Both slant products vanish when the slant degree exceeds the product degree.**
For $j>n$, the two singular slant products take values in degree $n-j<0$ of ordinary homology
and cohomology of $X$, respectively. In each case the zero-extended target is zero; the map
does not instead take values in degree zero.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, for the two slant products. The out-of-range formula uses
the ordinary complexes extended by zero to integer degrees. -/
lemma of_lt (n j : ℕ) (h : n < j) : homologyAt R X Y n j ((n : ℤ) - j) rfl = 0 ∧
    cohomologyAt R X Y n j ((n : ℤ) - j) rfl = 0 := by
  exact ⟨(isZero_singularHomologyIntFunctor_of_neg _ _ _ (by omega) X).eq_of_tgt ..,
    (isZero_homology_extendUpNat_neg (cochains (chains R X)) _ (by omega)).eq_of_tgt ..⟩

end AlgebraicTopology.SingularSlant
