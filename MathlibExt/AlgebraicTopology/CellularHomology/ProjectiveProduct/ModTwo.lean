/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Cycles
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Mod-two cellular groups on the finite rectangle of bidegrees
-/

public noncomputable section
open CategoryTheory HomologicalComplex
namespace CellularHomology.ProjectiveProduct
local notation "extend₀" => Function.ExtendByZero.hom _ Subtype.val
variable (m n : ℕ) (co : Bool)
local notation "K" => complex m n (ZMod 2) co

private lemma mod_two_d {i j : ℤ} (h : i = j + 1) : (K).d i j = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext; rw [read_adj co h]
  funext p; cases co <;> rcases p with ⟨a,b⟩ | a | a <;> cases a
  all_goals simp [differential, orient, show (2 : ZMod 2) = 0 by decide]

lemma all_d_zero (i j : ℤ) : (K).d i j = 0 := by
  by_cases h : (ComplexShape.down ℤ).Rel i j
  · exact mod_two_d m n co h.symm
  · exact (K).shape i j h

private def signedIndex (d : ℕ) : ℤ := if co then -(d : ℤ) else d

private def restrictLevel (d : ℕ) : piece m n (ZMod 2) co (signedIndex co d) ≃+
    ({p : Position m n // weight p = d} → ZMod 2) where
  toFun x := fun p => x.val p.val
  invFun f := ⟨extend₀ f, fun p h => (extend_read f p).trans (dite_eq_right fun he => h (by
    simp [grade, signedIndex, he]))⟩
  left_inv x := by
    apply Subtype.ext; funext p; by_cases h : weight p = d
    · exact (extend_read _ _).trans (dite_eq_left h)
    · have hz := x.property p (show grade co p ≠ signedIndex co d by
        cases co <;> simpa [grade, signedIndex] using h)
      rw [hz]; exact (extend_read _ _).trans (dite_eq_right h)
  right_inv f := funext fun p => (extend_read _ _).trans (dite_eq_left p.property)
  map_add' _ _ := rfl

/-- **Mod-two cellular groups have one coordinate for each surviving bidegree.**
Both cellular homology and cellular cohomology of $\mathbb{RP}^m\times\mathbb{RP}^n$ over
$\mathbb Z/2$ in degree $d$ are a copy of $\mathbb Z/2$ for every $(i,j)$ with $i+j=d$,
$0\le i\le m$, $0\le j\le n$. The marked coordinates are the original product cells.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 1, printed p. 280, for the cellular homology and cohomology groups. -/
def modTwo (d : ℕ) : (K).homology (if co then -(d : ℤ) else d) ≃+
    ({ij : Fin (m + 1) × Fin (n + 1) // ij.1.val + ij.2.val = d} → ZMod 2) :=
  let k := signedIndex co d
  let e := (K).zeroDifferentialHomologyIso k (all_d_zero m n co)
  e.toLinearEquiv.toAddEquiv.trans ((restrictLevel m n co d).trans
    (LinearEquiv.piCongrLeft' ℤ (fun _ => ZMod 2) (level d)).toAddEquiv)

lemma modTwo_read (d : ℕ) (v : piece m n (ZMod 2) co (if co then -(d : ℤ) else d))
    (p : {z : Position m n // weight z = d}) :
    modTwo m n co d ((K).zeroDifferentialClassMap _ (all_d_zero m n co) v) (level d p) =
      v.val p.val := by
  let k := signedIndex co d
  let h := all_d_zero m n co
  let z := ((K).zeroDifferentialHomologyIso k h).hom ((K).zeroDifferentialClassMap k h v)
  have eq : z = v := ConcreteCategory.congr_hom ((K).zeroDifferentialClassMap_homologyIso k h) v
  change z.val ((level d).symm (level d p)).val = v.val p.val
  rw [Equiv.symm_apply_apply, eq]

end CellularHomology.ProjectiveProduct
