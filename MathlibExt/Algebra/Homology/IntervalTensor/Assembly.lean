/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.IntervalTensor.Graded
import Mathlib.Tactic

/-!
# Turning the interval edge into a homotopy and reconstructing a chain map
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex Preadditive
namespace ChainComplex.IntervalTensor
universe u
variable {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ)

private def edgeAt (i j : ℕ) : C.X i ⟶ (tensor R C).X j :=
  if e : i + 1 = j then edge C i ≫ eqToHom (congrArg (tensor R C).X e) else 0

private lemma edgeAt_succ (i : ℕ) : edgeAt C i (i + 1) = edge C i := by simp [edgeAt]

/-- **The interval edge is a homotopy between the two vertex inclusions.**
With boundary $v_1-v_0$, inserting the edge in the first tensor factor gives a degree-one
operator satisfying $dH+Hd=i_1-i_0$. It is a homotopy from the last inclusion to the first
in the convention $f-g=dH+Hd$. Its component sends $c$ to $e\otimes c$ without a minus sign.

Source: The integral correspondence is posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 2, printed p. 280. Taking the identity on the interval tensor gives the edge
homotopy; the coefficient-ring version is derived here. -/
@[no_expose] def track : Homotopy (endpoint C true) (endpoint C false) where
  hom := edgeAt C
  zero i j h := by
    apply dite_eq_right; exact fun e => h e
  comm i := by
    simp only [endpoint_f]
    rw [Homotopy.prevD_chainComplex, edgeAt_succ]; cases i with
    | zero => rw [Homotopy.dNext_zero_chainComplex, zero_add, edge_d_zero]; abel
    | succ n => rw [Homotopy.dNext_succ_chainComplex, edgeAt_succ, edge_d_succ]; abel

lemma track_succ (i : ℕ) : (track C).hom i (i + 1) = edge C i := edgeAt_succ C i

variable {C} {D : ChainComplex (ModuleCat.{u} R) ℕ} {f₀ f₁ : C ⟶ D}

private abbrev row (h : Homotopy f₁ f₀) (n : ℕ) :=
  degreeMap C (f₀.f n) (f₁.f n) (fun j _ => h.hom j n)

private lemma vertex_row (h : Homotopy f₁ f₀) (v n) :
    vertex C v n ≫ row h n = if v then f₁.f n else f₀.f n := vertex_degreeMap ..

private lemma edge_row (h : Homotopy f₁ f₀) (j : ℕ) :
    edge C j ≫ row h (j + 1) = h.hom j (j + 1) := edge_degreeMap ..

private lemma row_d (h : Homotopy f₁ f₀) (n : ℕ) :
    row h (n + 1) ≫ D.d (n + 1) n = (tensor R C).d (n + 1) n ≫ row h n := by
  apply degree_ext C
  · intro v
    rw [← Category.assoc, vertex_row, ← Category.assoc, vertex_d, Category.assoc, vertex_row]
    cases v <;> simp [HomologicalComplex.Hom.comm]
  · intro j e
    obtain rfl : j = n := by omega
    simp only [eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, edge_row, ← Category.assoc]
    cases j with
    | zero =>
      rw [edge_d_zero, sub_comp, vertex_row, vertex_row]
      rw [h.comm 0, Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]; simp
    | succ k =>
      rw [edge_d_succ, sub_comp, sub_comp, vertex_row, vertex_row, Category.assoc, edge_row]
      rw [h.comm (k + 1), Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [Bool.false_eq_true, ite_false, ite_true]; abel

/-- **A specified homotopy extends its endpoint maps across the interval tensor.**
For maps $f_0,f_1:C\to D$ of nonnegative chain complexes of modules over a commutative ring,
let $H$ have degree one and satisfy $dH+Hd=f_1-f_0$. There is a chain map $I\otimes C\to D$
sending $v_i\otimes c$ to $f_i(c)$ and $e\otimes c$ to $H(c)$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 2, printed p. 280, for integral coefficients. The coefficient-ring version
is derived here. -/
@[no_expose] def assemble (h : Homotopy f₁ f₀) : tensor R C ⟶ D :=
  ChainComplex.ofHom _ (row_d h)

lemma vertex_assemble (h : Homotopy f₁ f₀) (v n) :
    vertex C v n ≫ (assemble h).f n = if v then f₁.f n else f₀.f n := vertex_row ..

lemma edge_assemble (h : Homotopy f₁ f₀) (n) :
    edge C n ≫ (assemble h).f (n + 1) = h.hom n (n + 1) := edge_row ..

end ChainComplex.IntervalTensor
