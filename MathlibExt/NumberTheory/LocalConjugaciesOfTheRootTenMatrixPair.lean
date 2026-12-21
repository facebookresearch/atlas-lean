/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

/-! # Local conjugacy and the integral intertwiners of least index for two root-ten matrices -/

namespace MetaMathlibExt
private abbrev R := Zsqrtd 10
private def u : Rˣ := Units.mkOfMulEqOne ⟨3,1⟩ ⟨-3,1⟩ (by decide)
private lemma gen1 (z : R) (H : z.norm = 1) : ∃ j : ℤ, z = (u ^ (2 * j)).val ∨ z =
    -(u ^ (2 * j)).val := by
  let s : Pell.Solution₁ 10 := .mk 19 6 (by decide)
  have fs : Pell.IsFundamental s := by
    refine ⟨by decide,by decide,?_⟩; intro b bx; change 19≤b.x
    by_contra! lt
    have E := b.prop
    have L := mul_nonneg (show 0≤18-b.x by omega) (show 0≤18+b.x by omega)
    have Y : -5≤b.y ∧ b.y≤5 := by
      constructor <;> by_contra! no <;> nlinarith [sq_nonneg (b.y-6),sq_nonneg (b.y+6)]
    rcases Y with ⟨l,r⟩; interval_cases h : b.y <;> interval_cases k : b.x <;> norm_num at E
  let t : Pell.Solution₁ 10 := .mk z.re z.im (by simpa [Zsqrtd.norm_def,pow_two,mul_assoc] using H)
  have lift : Unitary.toUnits s=u^2 := by apply Units.ext; decide
  obtain ⟨j,J|J⟩ := fs.eq_zpow_or_neg_zpow t
  all_goals refine ⟨j,?_⟩; have K := congrArg (fun b : Pell.Solution₁ 10 ↦ (b:R)) J
  all_goals have L : Unitary.toUnits (s^j) = u^(2*j) := by calc
    _ = (Unitary.toUnits s)^j := (Unitary.toUnits (R:=R)).map_zpow (s : unitary R) j
    _ = (u^(2:ℕ))^j := congrArg (·^j) lift
    _ = _ := (zpow_mul u 2 j).symm
  · exact Or.inl (K.trans (congrArg Units.val L))
  · exact Or.inr (K.trans (congrArg (fun b : Rˣ ↦ -b.val) L))
private lemma gen (z : R) (h : z.norm = 1 ∨ z.norm = -1) : ∃ j : ℤ, z = (u ^ j).val ∨ z =
    -(u ^ j).val := by
  rcases h with H|H
  · obtain ⟨j,J⟩ := gen1 z H; exact ⟨2*j,J⟩
  · have G : (z*u⁻¹.val).norm=1 := by rw [Zsqrtd.norm_mul,H]; decide
    obtain ⟨j,J|J⟩ := gen1 _ G
    all_goals refine ⟨2*j+1,?_⟩; rw [zpow_add,zpow_one,Units.val_mul]; have E :=
        congrArg (·*u.val) J
    all_goals rw [mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one] at E
    · exact Or.inl E
    · exact Or.inr (by rwa [neg_mul] at E)
private abbrev M (S : Type*) := Matrix (Fin 2) (Fin 2) S
private abbrev left (S : Type*) [CommRing S] : M S := !![3,10;1,3]
private abbrev right (S : Type*) [CommRing S] : M S := !![3,5;2,3]
private abbrev mat {S : Type*} [CommRing S] (a c : S) : M S := !![a,5*c;c,2*a]
private lemma inter {S : Type*} [CommRing S] (U : M S) :
    U*left S=right S*U ↔ U=mat (U 0 0) (U 1 0) := by
  constructor
  · intro h; have f := congrArg (fun m : M S ↦ m 0 0) h; have g := congrArg (fun m : M S ↦ m 1 0) h
    simp only [left, right, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.sum_univ_two, Matrix.cons_val_one,
      mul_one] at f g
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mat,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> first | linear_combination f | linear_combination g
  · intro e; rw [e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,left,right,mat] <;> ring
private lemma det {S : Type*} [CommRing S] (a c : S) : (mat a c).det=2*a^2-5*c^2 := by
  simp [mat,Matrix.det_fin_two];ring
private lemma solves {S : Type*} [CommRing S] (a c : S) : mat a c*left S=right S*mat a c :=
    (inter _).mpr rfl
private lemma un (m : ℕ) (h : 2 ≤ m) : ∃ U : M (ZMod m), IsUnit U ∧ U * left _ = right _ * U := by
  obtain ⟨k,t,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m≠0)
  let d := 5*t^2-2; obtain ⟨s,S⟩ := ho; have tpos : 0<t := by omega
  have T : 2≤5*t^2 := by nlinarith [sq_pos_of_pos tpos]
  have E : d+2=5*t^2 := by dsimp [d]; omega
  have cop : d.Coprime (2^k*t) := by
    apply Nat.coprime_of_dvd; intro p P H V; rcases P.dvd_mul.mp V with A|A
    · have pp := P.dvd_of_dvd_pow A
      have eq := ((Nat.dvd_prime Nat.prime_two).mp pp).resolve_left P.ne_one
      subst p
      obtain ⟨v,V⟩ : Odd (5*t^2) := (by decide : Odd 5).mul (show Odd (t^2) from (show Odd t from
          ⟨s,S⟩).pow)
      omega
    · have ed : p∣d+2 := E ▸ dvd_mul_of_dvd_right (dvd_pow A (by decide)) _
      have eq := ((Nat.dvd_prime Nat.prime_two).mp ((Nat.dvd_add_right H).mp
          ed)).resolve_left P.ne_one
      subst p; omega
  let c : ZMod (2^k*t) := t; refine ⟨mat 1 c,(Matrix.isUnit_iff_isUnit_det _).mpr ?_,solves ..⟩
  rw [det]
  have eq : (d:ZMod (2^k*t))+2=5*c^2 := by
    dsimp only [c]
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2^k*t)) E
  have H := (ZMod.isUnit_iff_coprime d (2^k*t)).mpr cop
  convert H.neg using 1; linear_combination eq
private lemma modfive (a c : ℤ) : 2*a^2-5*c^2≠1 ∧ 2*a^2-5*c^2≠ -1 := by
  have test : ∀ x : ZMod 5, 2*x^2≠1 ∧ 2*x^2≠ -1 := by decide
  constructor <;> intro h <;> have e := congrArg (Int.cast : ℤ →
      ZMod 5) h <;> push_cast at e <;> rw [show (5:ZMod 5)=0 by decide,zero_mul,
      sub_zero] at e <;> first | exact (test a).1 e | exact (test a).2 e
private lemma signnorm (j : ℤ) : (u^j).val.norm=(-1:ℤ)^j.natAbs := by
  have P (v : Rˣ) (H : v.val.norm= -1) (k : ℕ) : (v^k).val.norm=(-1:ℤ)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,Units.val_mul,Zsqrtd.norm_mul,ih,H]
  cases j with
  | ofNat k => exact P _ (by decide) k
  | negSucc k => rw [zpow_negSucc,← inv_pow]; exact P _ (by decide) _

/-- **Local conjugacies and intertwiners of least index for the root-ten pair.**
The matrices $A=\begin{pmatrix}3&10\\1&3\end{pmatrix}$ and $B=\begin{pmatrix}3&5\\2&3\end{pmatrix}$
of multiplication by $3+\sqrt{10}$ on two ideal bases are conjugate modulo every positive modulus,
but no determinant-one conjugator exists modulo five. Over the integers the least nonzero absolute
determinant of an intertwiner is two. Every minimizer comes from the coordinates of a signed power
of $3+√{10}$; its determinant is $2(-1)^j$.

Source: K. Conrad, [*Ideal classes and matrix conjugation over ℤ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/matrixconj.pdf),
Example 3.2, pp. 7–8, for the pair and its integral intertwiners. The modulo-five obstruction
is argued in reference [2] of that paper, an answer by Conrad to the MathOverflow question
“Stable conjugacy for integer matrices” (question 95536). Conjugacy modulo every modulus at
least 2, the least absolute determinant 2 and the classification of the intertwiners attaining
it are derived here. -/
public theorem the_local_conjugacies_and_minimal_integral_intertwiners_for_the_root_ten_matrix_pair
    :
    let A (S : Type) [CommRing S] : Matrix (Fin 2) (Fin 2) S := !![3,10;1,3]
    let B (S : Type) [CommRing S] : Matrix (Fin 2) (Fin 2) S := !![3,5;2,3]
    let v : (Zsqrtd 10)ˣ := Units.mkOfMulEqOne ⟨3,1⟩ ⟨-3,1⟩ (by decide)
    (∀ m : ℕ, 2≤m → ∃ U : Matrix (Fin 2) (Fin 2) (ZMod m), IsUnit U ∧ U*A _=B _*U) ∧
    (∀ U : Matrix (Fin 2) (Fin 2) (ZMod 5), U*A _=B _*U → U.det≠1) ∧
    IsLeast {d : ℤ | 0<d ∧ ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U*A _=B _*U ∧ |U.det|=d} 2 ∧
    ∀ U : Matrix (Fin 2) (Fin 2) ℤ, (U*A _=B _*U ∧ |U.det|=2) ↔
      ∃ (j : ℤ) (z : Zsqrtd 10), (z=(v^j).val ∨ z= -(v^j).val) ∧
        U=!![z.re,10*z.im;2*z.im,2*z.re] ∧ U.det=2*(-1)^j.natAbs := by
  refine ⟨un,?_,?_,?_⟩
  · intro U h; have H := (inter U).mp h; have D := congrArg Matrix.det H
    rw [det,show (5:ZMod 5)=0 by decide,zero_mul,sub_zero] at D
    exact D ▸ (show ∀ a : ZMod 5, 2*a^2≠1 by decide) _
  · refine ⟨⟨by decide,mat 1 0,solves ..,by decide⟩,?_⟩; rintro d ⟨pos,U,h,rfl⟩
    have D := congrArg Matrix.det ((inter U).mp h); rw [det] at D
    have ⟨a,b⟩ := modfive (U 0 0) (U 1 0)
    change 2≤|U.det|
    rw [D] at pos ⊢
    rcases abs_choice (2*(U 0 0)^2-5*(U 1 0)^2) with h|h <;> rw [h] at pos ⊢ <;> omega
  · intro U; constructor
    · rintro ⟨h,H⟩; have eq := (inter U).mp h; have D := congrArg Matrix.det eq; rw [det] at D
      let a := U 0 0; let c := U 1 0; change U.det=2*a^2-5*c^2 at D
      have e : 2∣c := by
        change |U.det|=2 at H
        have E : 2∣c^2 := by rcases abs_choice U.det with h|h <;> rw [h] at H <;> omega
        exact Int.prime_two.dvd_of_dvd_pow E
      obtain ⟨b,E⟩ := e; let z : R := ⟨a,b⟩; have N : U.det=2*z.norm := by
        rw [D,E]; change _=2*(a*a-10*b*b); ring
      change |U.det|=2 at H
      obtain ⟨j,J⟩ := gen z (by rcases abs_choice U.det with h|h <;> rw [h] at H <;> omega)
      refine ⟨j,z,J,?_,?_⟩
      · change U=!![a,10*b;2*b,2*a]
        change U=mat a c at eq
        rw [eq,E]
        dsimp only [mat];congr 2; ring
      · rw [N]; rcases J with J|J <;> rw [J] <;> simp only [Zsqrtd.norm_neg,signnorm]
    · rintro ⟨j,z,J,rfl,D⟩; constructor
      · convert solves (S:=ℤ) z.re (2*z.im) using 2 <;> dsimp [mat] <;> congr 2 <;> ring
      · rw [D,abs_mul,abs_pow]; norm_num

end MetaMathlibExt
