/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# Two cusps of the quadratic field of discriminant minus twenty

Use integral homogeneous coordinates. A matrix transports one pair to the other as
projective points if their determinant after the action vanishes. The two pairs are
nonzero, and every matrix used in this criterion is invertible over the fraction field.
-/

namespace MathlibExt.NumberTheory

open Matrix
open scoped MatrixGroups

/-- **Two quadratic cusps are equivalent over the integers of the field but not under SL₂(ℤ).**
Write $s=\sqrt{-5}$. Over $\mathbb Z[s]$ the determinant-one matrix
$\begin{pmatrix}-2s&-4+s\\4-s&-4-s\end{pmatrix}$ carries
$[3:1-s]$ to $[2:1+s]$. No determinant-one integral matrix carries the first to the
second, although interchanging the coordinates, of determinant minus one, does.

Source: Keith Conrad, *Ideal classes and SL₂*, Example 4.4, pp. 5–6 and footnote 2,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/SL2classno.pdf>. The obstruction is
proved here by comparing the rational and irrational coefficients. -/
public theorem minus_five_cusp_transport :
    let R := Zsqrtd (-5)
    let s : R := Zsqrtd.sqrtd
    let sends (A : Matrix (Fin 2) (Fin 2) R) :=
      (1+s) * (3*A 0 0 + (1-s)*A 0 1) = 2 * (3*A 1 0 + (1-s)*A 1 1)
    let A : Matrix (Fin 2) (Fin 2) R := !![-2*s, -4+s; 4-s, -4-s]
    let J : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;1,0]
    (∃ g : SL(2, R), g.val=A ∧ sends g.val) ∧
    (¬∃ g : SL(2, ℤ), sends (g.val.map (Int.castRingHom R))) ∧
    J.det= -1 ∧ sends (J.map (Int.castRingHom R)) := by
  intro R s sends A J
  have detA : A.det=1 := by rw [det_fin_two]; decide
  refine ⟨⟨⟨A,detA⟩,rfl,by change sends A; decide⟩,?_,by decide,by decide⟩
  rintro ⟨g,h⟩
  let a := g 0 0; let b := g 0 1; let c := g 1 0; let d := g 1 1
  have det : a*d-b*c=1 := (det_fin_two _).symm.trans g.property
  change (1+s)*(3*(a:R)+(1-s)*(b:R))=2*(3*(c:R)+(1-s)*(d:R)) at h
  have real := congrArg Zsqrtd.re h
  have imag := congrArg Zsqrtd.im h
  norm_num [R,s,Zsqrtd.sqrtd] at real imag
  have bval : b=c-a := by linarith
  rw [bval] at det
  have v : (3*a+2*d)*a=0 := by rw [show 3*a+2*d=0 by linarith,zero_mul]
  nlinarith [sq_nonneg (a-c),sq_nonneg a,sq_nonneg c]

end MathlibExt.NumberTheory
