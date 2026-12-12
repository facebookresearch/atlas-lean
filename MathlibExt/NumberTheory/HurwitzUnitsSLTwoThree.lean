/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hurwitz units and the special linear group modulo three

Use integral coordinates in the basis $1,i,j,(1+i+j+k)/2$ of the Hurwitz order. Reduction
of the corresponding multiplication table defines the matrix representation modulo three.
The norm detects its determinant. We check the kernel using the norm bound on coordinates,
and lift the determinant-one matrices using the axis and half-integral norm-one elements.

## References

* J. Voight, *Quaternion Algebras*, v1.0.7u, Lemma 11.2.1, pp. 160–161,
  <https://jvoight.github.io/quat-book.pdf>.
-/

namespace MathlibExt.NumberTheory

open Quaternion Matrix

private abbrev V := Fin 4 → ℤ
private abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 3)
private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

private def pack (v : V) : Quaternion ℚ :=
  ⟨v 0 + (v 3 : ℚ)/2, v 1 + (v 3 : ℚ)/2, v 2 + (v 3 : ℚ)/2, (v 3 : ℚ)/2⟩

private lemma pack_inj : Function.Injective pack := by
  intro v w h
  have h3 := congrArg (fun q : Quaternion ℚ ↦ q.imK * 2) h
  simp [pack] at h3
  have h0 := congrArg (fun q : Quaternion ℚ ↦ q.re) h
  have h1 := congrArg (fun q : Quaternion ℚ ↦ q.imI) h
  have h2 := congrArg (fun q : Quaternion ℚ ↦ q.imJ) h
  simp only [pack,h3,add_left_inj,Int.cast_inj] at h0 h1 h2
  funext i; fin_cases i <;> assumption

private def times (v w : V) : V := ![
  v 0*w 0-v 1*w 1-v 1*w 2-v 1*w 3+v 2*w 1-v 2*w 2-v 3*w 2-v 3*w 3,
  v 0*w 1+v 1*w 0-v 1*w 2+v 2*w 1+v 2*w 3+v 3*w 1-v 3*w 2,
  v 0*w 2-v 1*w 2-v 1*w 3+v 2*w 0+v 2*w 1+v 2*w 3+v 3*w 1,
  v 0*w 3+2*v 1*w 2+v 1*w 3-2*v 2*w 1-v 2*w 3+v 3*w 0-v 3*w 1+v 3*w 2+v 3*w 3]

private lemma pack_times (v w : V) : pack (times v w) = pack v * pack w := by
  ext <;> simp [pack,times] <;> ring

/-- **Integral coordinate model of the Hurwitz order.**
In the rational Hamilton quaternions, with $i^2=j^2=-1$ and $k=ij$, the Hurwitz order is
the integer span of $1,i,j,(1+i+j+k)/2$, with the inherited quaternion ring operations.

Source: J. Voight, *Quaternion Algebras*, v1.0.7u, Lemma 11.1.2, p. 160,
<https://jvoight.github.io/quat-book.pdf>. -/
@[expose] public def integralHurwitzSubring : Subring (Quaternion ℚ) where
  carrier := Set.range fun v : Fin 4 → ℤ ↦ (⟨v 0 + (v 3 : ℚ)/2, v 1 + (v 3 : ℚ)/2,
    v 2 + (v 3 : ℚ)/2, (v 3 : ℚ)/2⟩ : Quaternion ℚ)
  zero_mem' := by exact ⟨0,by ext <;> simp⟩
  one_mem' := by exact ⟨![1,0,0,0],by ext <;> simp⟩
  add_mem' := by
    change ∀ {x y}, x ∈ Set.range pack → y ∈ Set.range pack → x+y ∈ Set.range pack
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩; exact ⟨v+w,by ext <;> simp [pack] <;> ring⟩
  neg_mem' := by
    change ∀ {x}, x ∈ Set.range pack → -x ∈ Set.range pack
    rintro _ ⟨v,rfl⟩; exact ⟨-v,by ext <;> simp [pack] <;> ring⟩
  mul_mem' := by rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩; exact ⟨times v w,pack_times v w⟩

private abbrev O := integralHurwitzSubring
private noncomputable def coord (x : O) : V := x.property.choose
private lemma pack_coord (x : O) : pack (coord x) = x.val := x.property.choose_spec
private def elt (v : V) : O := ⟨pack v,v,rfl⟩
private lemma coord_elt (v : V) : coord (elt v) = v := pack_inj (pack_coord (elt v))
private lemma coord_one : coord (1 : O) = ![1,0,0,0] := by
  apply pack_inj; rw [pack_coord]; ext <;> simp [pack]
private lemma coord_mul (x y : O) : coord (x*y) = times (coord x) (coord y) := by
  apply pack_inj; rw [pack_times,pack_coord,pack_coord,pack_coord]; rfl

private def form (v : V) : ℤ := v 0^2+v 1^2+v 2^2+v 3^2+(v 0+v 1+v 2)*v 3
private lemma norm_pack (v : V) : normSq (pack v) = (form v : ℚ) := by
  simp [normSq_def',pack,form]; ring
private lemma norm_coord (x : O) : (form (coord x) : ℚ) = normSq x.val := by
  rw [← norm_pack,pack_coord]
private lemma form_unit (u : Oˣ) : form (coord u.val) = 1 := by
  have ht : form (coord u.val) * form (coord u.inv) = 1 := by
    apply Int.cast_injective (α := ℚ); push_cast; rw [norm_coord,norm_coord,← map_mul]
    change normSq ((u.val*u.inv : O).val) = 1; rw [u.val_inv]; exact map_one _
  have hnn : 0 ≤ form (coord u.val) := by
    exact_mod_cast (norm_coord u.val ▸ (normSq_nonneg (a := u.val.val)))
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,ht.symm⟩) with h | h <;> omega

private def matrixOf (v : V) : Mat :=
  let a : ZMod 3 := v 0; let b : ZMod 3 := v 1; let c : ZMod 3 := v 2; let d : ZMod 3 := v 3
  !![a+c-d,-b+c-d; b+c,a-c-d]

private lemma mat_mul (v w : V) : matrixOf (times v w) = matrixOf v * matrixOf w := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matrixOf,times,Matrix.mul_apply,Fin.sum_univ_succ] <;> grind only
private lemma mat_det (v : V) : (matrixOf v).det = (form v : ZMod 3) := by
  simp [matrixOf,form,Matrix.det_fin_two]; grind only

private noncomputable def reduceUnit : Oˣ →* SL where
  toFun u := ⟨matrixOf (coord u.val),by rw [mat_det,form_unit]; norm_num⟩
  map_one' := by
    apply Subtype.ext; change matrixOf (coord (1 : O)) = 1; rw [coord_one]; decide +kernel
  map_mul' u v := by apply Subtype.ext; change matrixOf (coord (u.val*v.val)) = _
                     rw [coord_mul,mat_mul]; rfl

private def conjCoord (v : V) : V := ![v 0+v 3,-v 1,-v 2,-v 3]
private lemma conj_pack (v : V) : pack (conjCoord v) = star (pack v) := by
  ext <;> simp [pack,conjCoord] <;> ring
private def asUnit (v : V) (h : form v = 1) : Oˣ := {
  val := elt v, inv := elt (conjCoord v)
  val_inv := by apply Subtype.ext; change pack v * pack (conjCoord v) = 1
                rw [conj_pack,self_mul_star,norm_pack,h]; norm_num
  inv_val := by apply Subtype.ext; change pack (conjCoord v) * pack v = 1
                rw [conj_pack,star_mul_self,norm_pack,h]; norm_num }

private lemma coord_bound (v : V) (h : form v = 1) (i : Fin 4) : -2 ≤ v i ∧ v i ≤ 2 := by
  have hd : (2*v 0+v 3)^2+(2*v 1+v 3)^2+(2*v 2+v 3)^2+(v 3)^2 = 4 := by
    unfold form at h; linear_combination 4*h
  have b (a : ℤ) (ha : a^2 ≤ 4) : -2 ≤ a ∧ a ≤ 2 := by
    constructor <;> by_contra! hn <;> nlinarith
  have h0 := sq_nonneg (2*v 0+v 3); have h1 := sq_nonneg (2*v 1+v 3)
  have h2 := sq_nonneg (2*v 2+v 3); have h3 := sq_nonneg (v 3)
  have b3 := b (v 3) (by omega)
  have b0 := b (2*v 0+v 3) (by omega)
  have b1 := b (2*v 1+v 3) (by omega)
  have b2 := b (2*v 2+v 3) (by omega)
  fin_cases i
  · change -2 ≤ v 0 ∧ v 0 ≤ 2; omega
  · change -2 ≤ v 1 ∧ v 1 ≤ 2; omega
  · change -2 ≤ v 2 ∧ v 2 ≤ 2; omega
  · exact b3

private def box (a b c d : Fin 5) : V := ![(a:ℤ)-2,(b:ℤ)-2,(c:ℤ)-2,(d:ℤ)-2]
private lemma box_check : ∀ a b c d : Fin 5, let v := box a b c d
    form v = 1 → matrixOf v = 1 → v = ![1,0,0,0] := by decide +kernel

private lemma red_inj : Function.Injective reduceUnit := by
  apply (injective_iff_map_eq_one _).mpr; intro u hu
  let v := coord u.val
  let n (i) : Fin 5 := ⟨(v i+2).toNat,by have := coord_bound v (form_unit u) i; omega⟩
  have hn (i) : (n i : ℤ)-2 = v i := by have := coord_bound v (form_unit u) i; dsimp [n]; omega
  have hv : box (n 0) (n 1) (n 2) (n 3) = v := by funext i; fin_cases i <;> apply hn
  have hh := box_check (n 0) (n 1) (n 2) (n 3); dsimp only at hh; rw [hv] at hh
  have hm : matrixOf v = 1 := congrArg Subtype.val hu
  have hz := hh (form_unit u) hm
  apply Units.ext; apply Subtype.ext; rw [← pack_coord u.val]
  change pack v = 1; rw [hz]; ext <;> simp [pack]

private def lifts : Fin 24 → V := ![
  ![-1,0,0,0], ![0,-1,0,0], ![0,0,-1,0], ![1,1,1,-2], ![-1,-1,-1,2], ![0,0,1,0],
  ![0,1,0,0], ![1,0,0,0], ![0,0,0,-1], ![-1,-1,-1,1], ![0,0,1,-1], ![-1,-1,0,1],
  ![0,1,0,-1], ![-1,0,-1,1], ![0,1,1,-1], ![-1,0,0,1], ![1,0,0,-1], ![0,-1,-1,1],
  ![1,0,1,-1], ![0,-1,0,1], ![1,1,0,-1], ![0,0,-1,1], ![1,1,1,-1], ![0,0,0,1]]

private lemma covers : ∀ a b c d : ZMod 3, a*d-b*c = 1 →
    ∃ i : Fin 24, form (lifts i) = 1 ∧ matrixOf (lifts i) = !![a,b;c,d] := by decide +kernel

private lemma red_surj : Function.Surjective reduceUnit := by
  rintro ⟨A,hA⟩; rw [Matrix.det_fin_two] at hA
  obtain ⟨i,hi,hm⟩ := covers _ _ _ _ hA
  refine ⟨asUnit (lifts i) hi,Subtype.ext ?_⟩
  change matrixOf (coord (elt (lifts i))) = A
  rw [coord_elt,hm]; ext j k; fin_cases j <;> fin_cases k <;> rfl

/-- **The Hurwitz unit group is the special linear group modulo three.**
Let $O$ be the rational Hamilton quaternion order with integral basis $1,i,j,(1+i+j+ij)/2$.
Its unit group is isomorphic to the determinant-one matrices of size two over $\mathbb F_3$.

Source: J. Voight, *Quaternion Algebras*, v1.0.7u, Lemma 11.2.1, pp. 160–161,
<https://jvoight.github.io/quat-book.pdf>. -/
public noncomputable def hurwitzUnitsModThreeEquiv : integralHurwitzSubringˣ ≃*
    Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  MulEquiv.ofBijective reduceUnit ⟨red_inj,red_surj⟩

/-- **Reduction matrix of a Hurwitz unit.**
Let $u$ be a unit of the Hurwitz order. Write $u=a+bi+cj+d(1+i+j+ij)/2$ with integers
$a,b,c,d$. Its image in the special linear group over the field of three elements has
rows $(a+c-d,-b+c-d)$ and $(b+c,a-c-d)$, with entries reduced modulo three.

Source: J. Voight, *Quaternion Algebras*, v1.0.7u, Lemma 11.2.1, pp. 160–161,
<https://jvoight.github.io/quat-book.pdf>. The coordinate matrix is derived here from
the displayed images of the two quaternion generators. -/
public theorem hurwitzUnitsModThreeEquiv_apply (u : integralHurwitzSubringˣ) (a b c d : ℤ)
    (hu : u.val.val = (⟨a + (d : ℚ) / 2, b + (d : ℚ) / 2,
      c + (d : ℚ) / 2, (d : ℚ) / 2⟩ : Quaternion ℚ)) :
    (hurwitzUnitsModThreeEquiv u).val =
      !![(a : ZMod 3) + c - d, -(b : ZMod 3) + c - d; (b : ZMod 3) + c, (a : ZMod 3) - c - d] := by
  have hc : coord u.val = ![a,b,c,d] := pack_inj ((pack_coord u.val).trans hu)
  change matrixOf (coord u.val) = _; rw [hc]; rfl

end MathlibExt.NumberTheory
