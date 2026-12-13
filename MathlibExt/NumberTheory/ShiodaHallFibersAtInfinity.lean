/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

namespace MetaMathlibExt
namespace HallInfinity
open Polynomial
noncomputable section
public abbrev Poly := ℚ[X]
private def aa0 : Poly :=
  59 + 62*X + 61*X^2 + 38*X^3 + 15*X^4 + 4*X^5
private lemma aa0Deg : aa0.natDegree=5 := by unfold aa0; compute_degree!
private lemma aa0Lead : aa0.coeff 5=4 := by
  norm_num [aa0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def aa1 : Poly :=
  62 + 122*X + 114*X^2 + 60*X^3 + 20*X^4
private lemma aa1Deg : aa1.natDegree=4 := by unfold aa1; compute_degree!
private lemma aa1Lead : aa1.coeff 4=20 := by
  norm_num [aa1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def aa2 : Poly :=
  497 + 313*X + 195*X^2 + 62*X^3
private lemma aa2Deg : aa2.natDegree=3 := by unfold aa2; compute_degree!
private lemma aa2Lead : aa2.coeff 3=62 := by
  norm_num [aa2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def aa3 : Poly :=
  227 + (-63)*X + 59*X^2
private lemma aa3Deg : aa3.natDegree=2 := by unfold aa3; compute_degree!
private lemma aa3Lead : aa3.coeff 2=59 := by
  norm_num [aa3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def aa4 : Poly :=
  (-23) + 16*X
private lemma aa4Deg : aa4.natDegree=1 := by unfold aa4; compute_degree!
private lemma aa4Lead : aa4.coeff 1=16 := by
  norm_num [aa4,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def aa5 : Poly :=
  1
private lemma aa5Deg : aa5.natDegree=0 := by unfold aa5; compute_degree!
private lemma aa5Lead : aa5.coeff 0=1 := by
  norm_num [aa5,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private lemma aaR4 : aa4.resultant aa5 1 0=1 := by
  rw [Polynomial.resultant_zero_right_deg,aa5Lead]; norm_num
private def aaQ3 : Poly := C (349/256:ℚ) + C (59/16:ℚ)*X
private lemma aaR3 : aa3.resultant aa4 2 1=66139 := by
  have h : aa3=C (66139/256:ℚ)*aa5+aa4*aaQ3 := by
    apply Polynomial.funext; intro x; norm_num [aa3,aa4,aaQ3,aa5,eval_ofNat]; ring
  have qd0 : aaQ3.natDegree≤1 := by unfold aaQ3; compute_degree
  have qd : aaQ3.natDegree+1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq aa4Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2=0+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq aa5Deg),
    aa4Lead,Polynomial.resultant_comm aa5 aa4 0 1,aaR4]; norm_num
private def aaQ2 : Poly := C (15411/3481:ℚ) + C (62/59:ℚ)*X
private lemma aaR2 : aa2.resultant aa3 3 2=112300153600 := by
  have h : aa2=C (76880/3481:ℚ)*aa4+aa3*aaQ2 := by
    apply Polynomial.funext; intro x; norm_num [aa2,aa3,aaQ2,aa4,eval_ofNat]; ring
  have qd0 : aaQ2.natDegree≤1 := by unfold aaQ2; compute_degree
  have qd : aaQ2.natDegree+2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq aa3Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3=1+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq aa4Deg),
    aa3Lead,Polynomial.resultant_comm aa4 aa3 1 2,aaR3]; norm_num
private def aaQ1 : Poly := C (-45/961:ℚ) + C (10/31:ℚ)*X
private lemma aaR1 : aa1.resultant aa2 4 3=22883116518400 := by
  have h : aa1=C (361/961:ℚ)*aa3+aa2*aaQ1 := by
    apply Polynomial.funext; intro x; norm_num [aa1,aa2,aaQ1,aa3,eval_ofNat]; ring
  have qd0 : aaQ1.natDegree≤1 := by unfold aaQ1; compute_degree
  have qd : aaQ1.natDegree+3≤4 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq aa2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 4=2+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq aa3Deg),
    aa2Lead,Polynomial.resultant_comm aa3 aa2 2 3,aaR2]; norm_num
private def aaQ0 : Poly := C (3/20:ℚ) + C (1/5:ℚ)*X
private lemma aaR0 : aa0.resultant aa1 5 4=915324660736 := by
  have h : aa0=C (1/10:ℚ)*aa2+aa1*aaQ0 := by
    apply Polynomial.funext; intro x; norm_num [aa0,aa1,aaQ0,aa2,eval_ofNat]; ring
  have qd0 : aaQ0.natDegree≤1 := by unfold aaQ0; compute_degree
  have qd : aaQ0.natDegree+4≤5 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq aa1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 5=3+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq aa2Deg),
    aa1Lead,Polynomial.resultant_comm aa2 aa1 3 4,aaR1]; norm_num
private lemma aaDer : aa0.derivative=aa1 := by
  simp [aa0,aa1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]; ring
private lemma aaDisc : aa0.discr=228831165184 := by
  have pos : 0<aa0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [aa0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [aa0Deg,aaDer,show 5-1=4 by decide,aaR0,Polynomial.leadingCoeff,aa0Deg,aa0Lead] at h
  norm_num at h ⊢; linarith
private lemma aaSep : aa0.Separable := by
  change IsCoprime aa0 aa0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := aa0Deg; rw [e] at h; simp at h),h⟩
  change aa0.resultant aa0.derivative aa0.natDegree aa0.derivative.natDegree=0 at z
  rw [aa0Deg,aaDer,aa1Deg,aaR0] at z; norm_num at z
private def dd0 : Poly :=
  128 + 13*X^2 + 1*X^4
private lemma dd0Deg : dd0.natDegree=4 := by unfold dd0; compute_degree!
private lemma dd0Lead : dd0.coeff 4=1 := by
  norm_num [dd0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def dd1 : Poly :=
  26*X + 4*X^3
private lemma dd1Deg : dd1.natDegree=3 := by unfold dd1; compute_degree!
private lemma dd1Lead : dd1.coeff 3=4 := by
  norm_num [dd1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def dd2 : Poly :=
  256 + 13*X^2
private lemma dd2Deg : dd2.natDegree=2 := by unfold dd2; compute_degree!
private lemma dd2Lead : dd2.coeff 2=13 := by
  norm_num [dd2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def dd3 : Poly :=
  (-1)*X
private lemma dd3Deg : dd3.natDegree=1 := by unfold dd3; compute_degree!
private lemma dd3Lead : dd3.coeff 1=(-1:ℚ) := by
  norm_num [dd3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def dd4 : Poly :=
  1
private lemma dd4Deg : dd4.natDegree=0 := by unfold dd4; compute_degree!
private lemma dd4Lead : dd4.coeff 0=1 := by
  norm_num [dd4,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private lemma ddR3 : dd3.resultant dd4 1 0=1 := by
  rw [Polynomial.resultant_zero_right_deg,dd4Lead]; norm_num
private def ddQ2 : Poly := (-13)*X
private lemma ddR2 : dd2.resultant dd3 2 1=256 := by
  have h : dd2=C 256*dd4+dd3*ddQ2 := by
    apply Polynomial.funext; intro x; norm_num [dd2,dd3,ddQ2,dd4,eval_ofNat]; ring
  have qd0 : ddQ2.natDegree≤1 := by unfold ddQ2; compute_degree
  have qd : ddQ2.natDegree+1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq dd3Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2=0+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq dd4Deg),
    dd3Lead,Polynomial.resultant_comm dd4 dd3 0 1,ddR3]; norm_num
private def ddQ1 : Poly := C (4/13:ℚ)*X
private lemma ddR1 : dd1.resultant dd2 3 2=120472576 := by
  have h : dd1=C (686/13:ℚ)*dd3+dd2*ddQ1 := by
    apply Polynomial.funext; intro x; norm_num [dd1,dd2,ddQ1,dd3,eval_ofNat]; ring
  have qd0 : ddQ1.natDegree≤1 := by unfold ddQ1; compute_degree
  have qd : ddQ1.natDegree+2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq dd2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3=1+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq dd3Deg),
    dd2Lead,Polynomial.resultant_comm dd3 dd2 1 2,ddR2]; norm_num
private def ddQ0 : Poly := C (1/4:ℚ)*X
private lemma ddR0 : dd0.resultant dd1 4 3=240945152 := by
  have h : dd0=C (1/2:ℚ)*dd2+dd1*ddQ0 := by
    apply Polynomial.funext; intro x; norm_num [dd0,dd1,ddQ0,dd2,eval_ofNat]; ring
  have qd0 : ddQ0.natDegree≤1 := by unfold ddQ0; compute_degree
  have qd : ddQ0.natDegree+3≤4 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq dd1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 4=2+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq dd2Deg),
    dd1Lead,Polynomial.resultant_comm dd2 dd1 2 3,ddR1]; norm_num
private lemma ddDer : dd0.derivative=dd1 := by
  simp [dd0,dd1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]; ring
private lemma ddDisc : dd0.discr=240945152 := by
  have pos : 0<dd0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [dd0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [dd0Deg,ddDer,show 4-1=3 by decide,ddR0,Polynomial.leadingCoeff,dd0Deg,dd0Lead] at h
  norm_num at h ⊢; linarith
private lemma ddSep : dd0.Separable := by
  change IsCoprime dd0 dd0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := dd0Deg; rw [e] at h; simp at h),h⟩
  change dd0.resultant dd0.derivative dd0.natDegree dd0.derivative.natDegree=0 at z
  rw [dd0Deg,ddDer,dd1Deg,ddR0] at z; norm_num at z
private lemma ordFactor (a : ℚ)
    (n : ℕ) (p q : Poly) (e : p = q * (X - C a) ^ n) (nz : q.eval a ≠ 0) :
    p.rootMultiplicity a=n := by
  have h : q≠0 := fun z => nz (by simp [z])
  rw [e,rootMultiplicity_mul_X_sub_C_pow h,rootMultiplicity_eq_zero nz,zero_add]
/-- The first Shioda–Hall equation over the affine base. -/
public def aW : WeierstrassCurve Poly := ⟨0,4 + 7*X + 6*X^2 + 3*X^3 + 1*X^4,0,(-4) + (-6)*X +
    (-4)*X^2 + (-2)*X^3,1 + 1*X + 1*X^2⟩
/-- The same equation in the chart at infinity, after the weight-four and weight-six scaling. -/
public def aI : WeierstrassCurve Poly := ⟨0,1 + 3*X + 6*X^2 + 7*X^3 + 4*X^4,0,(-2)*X^5 +
    (-4)*X^6 + (-6)*X^7 + (-4)*X^8,1*X^10 + 1*X^11 + 1*X^12⟩
private lemma aDisc : aW.Δ=(-16)*aa0 := by
  dsimp [aW,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈,aa0]; ring
private lemma aC : (aI.c₄).rootMultiplicity 0=0 := by
  apply ordFactor 0 0 _ (16 + 96*X + 336*X^2 + 800*X^3 + 1376*X^4 + 1824*X^5 + 1744*X^6 +
    1184*X^7 + 448*X^8)
  · dsimp [aI,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; simp only [map_zero,sub_zero]; ring
  · norm_num [eval_ofNat]
private lemma aD : (aI.Δ).rootMultiplicity 0=19 := by
  apply ordFactor 0 19 _ ((-64) + (-240)*X + (-608)*X^2 + (-976)*X^3 + (-992)*X^4 + (-944)*X^5)
  · dsimp [aI,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; simp only [map_zero,sub_zero]; ring
  · norm_num [eval_ofNat]
private lemma aSet : (aW.Δ).rootSet (AlgebraicClosure ℚ)=aa0.rootSet (AlgebraicClosure ℚ) := by
  have h : (-16:Poly)≠0 := by norm_num
  have n : aa0≠0 := fun e => by have k := aa0Deg; rw [e] at k; simp at k
  ext x; rw [aDisc,mem_rootSet_of_ne (mul_ne_zero h n),mem_rootSet_of_ne n]; simp [map_ofNat]
private lemma aCount : Nat.card (aW.Δ.rootSet (AlgebraicClosure ℚ))=5 := by
  rw [aSet,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree aaSep (IsAlgClosed.splits _),aa0Deg]
private def aGramDiag : Fin 18→ℚ := ![2, (3/2), (4/3), (5/4), (6/5), (7/6), (8/7), (9/8),
    (10/9), (11/10), (12/11), (13/12), (14/13), (15/14), (16/15), (17/16), (18/17), (19/18)]
private def aGramLower (i j : Fin 18) : ℚ :=
  if i=j then 1 else if i=1 ∧ j=0 then (-1/2) else
  if i=2 ∧ j=1 then (-2/3) else
  if i=3 ∧ j=2 then (-3/4) else
  if i=4 ∧ j=3 then (-4/5) else
  if i=5 ∧ j=4 then (-5/6) else
  if i=6 ∧ j=5 then (-6/7) else
  if i=7 ∧ j=6 then (-7/8) else
  if i=8 ∧ j=7 then (-8/9) else
  if i=9 ∧ j=8 then (-9/10) else
  if i=10 ∧ j=9 then (-10/11) else
  if i=11 ∧ j=10 then (-11/12) else
  if i=12 ∧ j=11 then (-12/13) else
  if i=13 ∧ j=12 then (-13/14) else
  if i=14 ∧ j=13 then (-14/15) else
  if i=15 ∧ j=14 then (-15/16) else
  if i=16 ∧ j=15 then (-16/17) else
  if i=17 ∧ j=16 then (-17/18) else 0
private lemma aGramDet : (CartanMatrix.A 18).det=(19:ℤ) := by
  let A : Matrix (Fin 18) (Fin 18) ℤ := CartanMatrix.A 18
  let L : Matrix (Fin 18) (Fin 18) ℚ := aGramLower
  let d := aGramDiag
  have cert : (Int.castRingHom ℚ).mapMatrix A=(L*Matrix.diagonal d)*L.transpose := by
    ext i j; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    exact (by decide +kernel : ∀ i j : Fin 18,((A i j:ℤ):ℚ)=∑ k,L i k*d k*L j k) i j
  have tri : L.IsLowerTriangular := (by decide +kernel : ∀ i j : Fin 18,i<j → L i j=0)
  have ld : L.det=1 := (Matrix.det_of_isLowerTriangular _ tri).trans (by decide +kernel)
  have h := congrArg Matrix.det cert
  rw [←RingHom.map_det,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,
    ld,one_mul,mul_one] at h
  have dval : (∏ i,d i)=(19:ℚ) := by decide +kernel
  exact Int.cast_injective (α:=ℚ) (h.trans dval)
/-- The second Shioda–Hall equation over the affine base. -/
public def dW : WeierstrassCurve Poly := ⟨0,8*X + 1*X^3,0,(-128) + (-32)*X^2,256*X⟩
/-- The same equation in the chart at infinity, after the weight-four and weight-six scaling. -/
public def dI : WeierstrassCurve Poly := ⟨0,1*X + 8*X^3,0,(-32)*X^6 + (-128)*X^8,256*X^11⟩
private lemma dDisc : dW.Δ=(1048576)*dd0 := by
  dsimp [dW,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈,dd0]; ring
private lemma dC : (dI.c₄).rootMultiplicity 0=2 := by
  apply ordFactor 0 2 _ (16 + 256*X^2 + 2560*X^4 + 6144*X^6)
  · dsimp [dI,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; simp only [map_zero,sub_zero]; ring
  · norm_num [eval_ofNat]
private lemma dD : (dI.Δ).rootMultiplicity 0=20 := by
  apply ordFactor 0 20 _ (1048576 + 13631488*X^2 + 134217728*X^4)
  · dsimp [dI,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; simp only [map_zero,sub_zero]; ring
  · norm_num [eval_ofNat]
private lemma dSet : (dW.Δ).rootSet (AlgebraicClosure ℚ)=dd0.rootSet (AlgebraicClosure ℚ) := by
  have h : (1048576:Poly)≠0 := by norm_num
  have n : dd0≠0 := fun e => by have k := dd0Deg; rw [e] at k; simp at k
  ext x; rw [dDisc,mem_rootSet_of_ne (mul_ne_zero h n),mem_rootSet_of_ne n]; simp [map_ofNat]
private lemma dCount : Nat.card (dW.Δ.rootSet (AlgebraicClosure ℚ))=4 := by
  rw [dSet,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree ddSep (IsAlgClosed.splits _),dd0Deg]
private def dGramDiag : Fin 18→ℚ := ![2, (3/2), (4/3), (5/4), (6/5), (7/6), (8/7), (9/8),
    (10/9), (11/10), (12/11), (13/12), (14/13), (15/14), (16/15), (17/16), (18/17), (2/9)]
private def dGramLower (i j : Fin 18) : ℚ :=
  if i=j then 1 else if i=1 ∧ j=0 then (-1/2) else
  if i=2 ∧ j=1 then (-2/3) else
  if i=3 ∧ j=2 then (-3/4) else
  if i=4 ∧ j=3 then (-4/5) else
  if i=5 ∧ j=4 then (-5/6) else
  if i=6 ∧ j=5 then (-6/7) else
  if i=7 ∧ j=6 then (-7/8) else
  if i=8 ∧ j=7 then (-8/9) else
  if i=9 ∧ j=8 then (-9/10) else
  if i=10 ∧ j=9 then (-10/11) else
  if i=11 ∧ j=10 then (-11/12) else
  if i=12 ∧ j=11 then (-12/13) else
  if i=13 ∧ j=12 then (-13/14) else
  if i=14 ∧ j=13 then (-14/15) else
  if i=15 ∧ j=14 then (-15/16) else
  if i=16 ∧ j=15 then (-16/17) else
  if i=17 ∧ j=15 then (-16/17) else
  if i=17 ∧ j=16 then (-8/9) else 0
private lemma dGramDet : (CartanMatrix.D 18).det=(4:ℤ) := by
  let A : Matrix (Fin 18) (Fin 18) ℤ := CartanMatrix.D 18
  let L : Matrix (Fin 18) (Fin 18) ℚ := dGramLower
  let d := dGramDiag
  have cert : (Int.castRingHom ℚ).mapMatrix A=(L*Matrix.diagonal d)*L.transpose := by
    ext i j; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    exact (by decide +kernel : ∀ i j : Fin 18,((A i j:ℤ):ℚ)=∑ k,L i k*d k*L j k) i j
  have tri : L.IsLowerTriangular := (by decide +kernel : ∀ i j : Fin 18,i<j → L i j=0)
  have ld : L.det=1 := (Matrix.det_of_isLowerTriangular _ tri).trans (by decide +kernel)
  have h := congrArg Matrix.det cert
  rw [←RingHom.map_det,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,
    ld,one_mul,mul_one] at h
  have dval : (∏ i,d i)=(4:ℚ) := by decide +kernel
  exact Int.cast_injective (α:=ℚ) (h.trans dval)
private abbrev ZV (n : ℕ) := Fin n→ℤ
private def norm {n : ℕ} (v : ZV n) := ∑ i,v i^2
private def mass {n : ℕ} (v : ZV n) := ∑ i,v i
private lemma supportTwo {n : ℕ} (v : ZV n) (h : norm v = 2) : ∃ i j : Fin n, i<j ∧
    (v i=1 ∨ v i= -1) ∧ (v j=1 ∨ v j= -1) ∧ ∀ k,k≠i → k≠j → v k=0 := by
  let S := Finset.univ.filter (fun i => v i≠0)
  have small (i : Fin n) : v i=0 ∨ v i=1 ∨ v i= -1 := by
    have b := Finset.single_le_sum (f:=fun k : Fin n => v k^2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
    change v i^2≤norm v at b; rw [h] at b
    by_contra! k; rcases le_or_gt (v i) 0 with z|z
    · have : v i≤ -2 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show v i+2≤0 by omega) (show v i-2≤0 by omega)]
    · have : 2≤v i := by omega
      nlinarith [mul_nonneg (show 0≤v i-2 by omega) (show 0≤v i+2 by omega)]
  have count : (S.card:ℤ)=norm v := by
    dsimp [S,norm]; rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro i _; rcases small i with hv|hv|hv <;> rw [hv] <;> norm_num
  obtain ⟨i,j,ij,e⟩ := Finset.card_eq_two.mp (show S.card=2 by rw [h] at count; omega)
  have hit (k : Fin n) : v k≠0 ↔ k=i ∨ k=j := by
    have hz : k∈S ↔ v k≠0 := by simp [S]
    simp only [←hz,e,Finset.mem_insert,Finset.mem_singleton]
  have hi := (small i).resolve_left ((hit i).mpr (Or.inl rfl))
  have hj := (small j).resolve_left ((hit j).mpr (Or.inr rfl))
  have off (k) (ki : k≠i) (kj : k≠j) : v k=0 := by by_contra q; exact ((hit k).mp q).elim ki kj
  rcases lt_or_gt_of_ne ij with k|k
  · exact ⟨i,j,k,hi,hj,off⟩
  · exact ⟨j,i,k,hj,hi,fun k a b => off k b a⟩
private abbrev Code (n : ℕ) := Fin n × Fin n × Bool × Bool
private def keys (n : ℕ) (sumZero : Bool) := Finset.univ.filter (fun c : Code n => c.1<c.2.1 ∧
    (sumZero=true → c.2.2.1≠c.2.2.2))
private def sign (b : Bool) : ℤ := if b then 1 else -1
private def vec {n : ℕ} (c : Code n) (k : Fin n) : ℤ := if k=c.1 then sign c.2.2.1 else if
    k=c.2.1 then sign c.2.2.2 else 0
private lemma injVec {n : ℕ} {b : Bool} : Set.InjOn (vec (n:=n)) (keys n b) := by
  rintro ⟨i,j,u,v⟩ hc ⟨i',j',u',v'⟩ hd eq; have ij : i<j := (Finset.mem_filter.mp hc).2.1
  have ij' : i'<j' := (Finset.mem_filter.mp hd).2.1
  have support (i j k : Fin n) (u v : Bool) : vec (i,j,u,v) k≠0 ↔ k=i ∨ k=j := by
    cases u <;> cases v <;> unfold vec sign <;> dsimp only <;> split_ifs <;> simp_all
  have pair (x : Fin n) : (x=i ∨ x=j) ↔ x=i' ∨ x=j' := by
    rw [←support i j x u v,←support i' j' x u' v',eq]
  have lo := (pair i).mp (Or.inl rfl); have hi := (pair j).mp (Or.inr rfl)
  have lo' := (pair i').mpr (Or.inl rfl); have hi' := (pair j').mpr (Or.inr rfl)
  obtain rfl : i=i' := by omega
  obtain rfl : j=j' := by omega
  have a := congrFun eq i; have b := congrFun eq j; dsimp [vec] at a b
  simp [ij.ne.symm] at a b
  cases u <;> cases u' <;> cases v <;> cases v' <;> simp_all [sign]
private lemma cardRoots {n : ℕ} (b : Bool) :
    ({v : ZV n | norm v=2 ∧ (if b then mass v=0 else Even (mass v))}:Set _).ncard=(keys n
      b).card := by
  have eq : {v : ZV n | norm v=2 ∧ (if b then mass v=0 else Even (mass v))}=vec ''
    (keys n b : Set (Code n)) := by
    ext v; constructor
    · rintro ⟨hn,hm⟩; obtain ⟨i,j,lt,hi,hj,off⟩ := supportTwo v hn
      have sum : mass v=v i+v j := Finset.sum_eq_add i j lt.ne (fun k _ e => off k e.1 e.2)
        (by simp) (by simp)
      let a := decide (v i=1); let c := decide (v j=1)
      have ha : sign a=v i := by rcases hi with h|h <;> simp [a,sign,h]
      have hc : sign c=v j := by rcases hj with h|h <;> simp [c,sign,h]
      refine ⟨(i,j,a,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,?_⟩,?_⟩
      · intro z; subst b; simp only [ite_true] at hm; intro h
        have H : v i=v j := ha.symm.trans ((congrArg sign h).trans hc); omega
      · funext k; by_cases ei : k=i
        · simpa [vec,ei] using ha
        · by_cases ej : k=j
          · simpa [vec,ei,ej,lt.ne.symm] using hc
          · simp [vec,ei,ej,off _ ei ej]
    · rintro ⟨⟨i,j,a,c⟩,mem,rfl⟩; obtain ⟨lt,diff⟩ := (Finset.mem_filter.mp mem).2
      have sum (p : ℤ→ℤ) (h : p 0=0) : (∑ k,p (vec (i,j,a,c) k))=p (sign a)+p (sign c) := by
        rw [Finset.sum_eq_add i j (show i≠j from lt.ne) (by intro k _ e; simp [vec,e.1,e.2,
          h]) (by simp) (by simp)]; simp [vec,lt.ne.symm]
      change norm _=2 ∧ _; constructor
      · unfold norm; rw [sum (·^2) (by norm_num)]; cases a <;> cases c <;> decide
      · have h := sum id rfl; change mass (vec (i,j,a,c))=sign a+sign c at h
        cases b <;> cases a <;> cases c <;> simp_all [sign]
  rw [eq,←Finset.coe_image,Set.ncard_coe_finset,Finset.card_image_iff.mpr injVec]
/-- Roots of the sum-zero integral lattice in nineteen coordinates. -/
public def rootsA := {v : Fin 19→ℤ | norm v=2 ∧ mass v=0}
/-- Roots of the even-sum integral lattice in eighteen coordinates. -/
public def rootsD := {v : Fin 18→ℤ | norm v=2 ∧ Even (mass v)}
private lemma counts : rootsA.ncard=342 ∧ rootsD.ncard=612 := by
  have a := cardRoots (n:=19) true; have d := cardRoots (n:=18) false
  exact ⟨a.trans (by decide +kernel),d.trans (by decide +kernel)⟩
/-- The standard simple roots as vectors in the two coordinate lattices. -/
private def simpleA (i : Fin 18) (k : Fin 19) : ℤ := if k.val=i.val then 1 else if
    k.val=i.val+1 then -1 else 0
private def simpleD (i k : Fin 18) : ℤ := if i=17 then (if k=16 ∨ k=17 then 1 else 0) else if
    k=i then 1 else if k.val=i.val+1 then -1 else 0
private lemma isGram (i j : Fin 18) : (∑ k : Fin 19,simpleA i k*simpleA j k)=CartanMatrix.A 18 i j ∧
    (∑ k : Fin 18,simpleD i k*simpleD j k)=CartanMatrix.D 18 i j := by
  let check (a b : Fin 18) := decide ((∑ k : Fin 19,simpleA a k*simpleA b k)=CartanMatrix.A 18 a b ∧
    (∑ k : Fin 18,simpleD a k*simpleD b k)=CartanMatrix.D 18 a b)
  have all : (List.finRange 18).all (fun a => (List.finRange 18).all (check a))=true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_finRange
    i)) j (List.mem_finRange j))
/-- The relevant characteristic-zero Tate classification applied to these minimal charts. -/
public def TypeAtInfinity (b : Bool) : ℕ×ℕ := if b then (dI.c₄.rootMultiplicity 0,
    dI.Δ.rootMultiplicity 0) else (aI.c₄.rootMultiplicity 0,aI.Δ.rootMultiplicity 0)
end
end HallInfinity
open HallInfinity Polynomial

/-- **Two rank-eighteen root fibers at infinity on the Shioda–Hall surfaces.**
The two equations are y²=x³+(t⁴+3t³+6t²+7t+4)x²−2(t³+2t²+3t+2)x+t²+t+1 and
y²=x³+(t³+8t)x²−(32t²+128)x+256t. Their discriminants are −16 times
4t⁵+15t⁴+38t³+61t²+62t+59 and 2²⁰ times t⁴+13t²+128, respectively. These residual
polynomials have discriminants 228831165184 and 240945152. All five and four finite
singular fibers, respectively, are nodal by the simple-discriminant criterion.

Putting u=1/t and scaling x=u⁻⁴X, y=u⁻⁶Y gives orders (0,19) and (2,20) for (c₄,Δ)
at infinity. The c₄ orders are less than four, so both charts are minimal. The characteristic-zero
Kodaira criterion, used as an input, gives types I₁₉ and I₁₄* and hence A₁₈ and D₁₈.
Their Cartan determinants are 19 and 4, and their norm-two vector counts are 342 and 612 in
the sum-zero and even-sum coordinate lattices. This does not identify a full Néron–Severi lattice.

Source: N. D. Elkies, *Shimura curve computations via K3 surfaces of Néron–Severi rank at
least 19*, [§2, p. 8](https://arxiv.org/pdf/0802.1301#page=8) and
[§5, equation (19), p. 14](https://arxiv.org/pdf/0802.1301#page=14), gives the two models.
The discriminants, orders, determinants and root counts are computed from the equations. -/
public theorem two_rank_eighteen_root_fibers_at_infinity_on_the_shioda_hall_surfaces :
    TypeAtInfinity false=(0,19) ∧ TypeAtInfinity true=(2,20) ∧
    Nat.card (aW.Δ.rootSet (AlgebraicClosure ℚ))=5 ∧ Nat.card (dW.Δ.rootSet (AlgebraicClosure
      ℚ))=4 ∧
    (∃ p q : Poly,aW.Δ= -16*p ∧ dW.Δ=1048576*q ∧ p.discr=228831165184 ∧ q.discr=240945152 ∧
      p.Separable ∧ q.Separable) ∧
    (CartanMatrix.A 18).det=19 ∧ (CartanMatrix.D 18).det=4 ∧ rootsA.ncard=342 ∧
      rootsD.ncard=612 := by
  exact ⟨Prod.ext aC aD,Prod.ext dC dD,aCount,dCount,⟨_,_,aDisc,dDisc,aaDisc,ddDisc,aaSep,
    ddSep⟩,aGramDet,dGramDet,counts⟩
end MetaMathlibExt
