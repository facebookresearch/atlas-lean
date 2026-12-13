/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MinimalThreeLifts
public local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev O := ℤ_[3]
/-- The quadratic order with generator t satisfying t²=3t. -/
public abbrev Order := QuadraticAlgebra ℤ_[3] 0 3
private noncomputable abbrev t : Order := QuadraticAlgebra.omega
/-- The two coordinates given by evaluation at zero and at three. -/
public noncomputable def coordinates : Order →ₐ[ℤ_[3]] (ℤ_[3] × ℤ_[3]) :=
  (QuadraticAlgebra.lift ⟨0,by simp⟩).prod (QuadraticAlgebra.lift ⟨3,by simp⟩)
private lemma coords (z : Order) : coordinates z=(z.re,z.re+3*z.im) := by
  ext <;> simp [coordinates,mul_comm]
private lemma injective : Function.Injective coordinates := by
  intro z w h; rw [coords,coords,Prod.mk.injEq] at h
  apply QuadraticAlgebra.ext h.1; rw [h.1] at h; exact mul_left_cancel₀ (by norm_num : (3:O)≠0)
    (add_left_cancel h.2)
private lemma image (a b : O) : (a,b)∈coordinates.range ↔ 3∣b-a := by
  constructor
  · rintro ⟨z,h⟩; change coordinates z=(a,b) at h; rw [coords,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨z.im,by ring⟩
  · rintro ⟨u,h⟩; refine ⟨⟨a,u⟩,?_⟩; change coordinates ⟨a,u⟩=(a,b); rw [coords]; congr 1
    change a+3*u=b; linear_combination -h
/-- Reduction of the coefficient ring at depth n. -/
public noncomputable instance residualAlgebra (n : ℕ) : Algebra ℤ_[3] (ZMod (3^n)) :=
  (PadicInt.toZModPow n).toAlgebra
/-- A character is determined by the image of t, a root of u(u−3)=0. -/
public noncomputable def rootsEquiv (R : Type*) [CommRing R] [Algebra ℤ_[3] R] :
    (Order →ₐ[ℤ_[3]] R) ≃ {u : R // u*(u-3)=0} :=
  (QuadraticAlgebra.lift.symm).trans (Equiv.subtypeEquivRight fun u => by
    simp only [Algebra.smul_def,map_zero,map_ofNat,zero_mul,zero_add]; constructor <;> intro h <;>
      linear_combination h)
private lemma evalT {R : Type*} [CommRing R] [Algebra O R] (f : Order →ₐ[O] R) :
    ((rootsEquiv R f : _) : R)=f t := rfl
private lemma classify (k : ℕ) (v : ℤ) : (3:ℤ)^(k+3) ∣ v*(v-3) ↔
    3^(k+2) ∣ v ∨ 3^(k+2) ∣ v-3 := by
  have p : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have three : (3:ℤ)∣3^(k+2) := dvd_pow_self _ (by omega)
  constructor
  · intro h
    have d := (dvd_pow_self (3:ℤ) (by omega : k+3≠0)).trans h
    have dv : (3:ℤ) ∣ v := by rcases p.dvd_mul.mp d with h|h <;> omega
    obtain ⟨w,rfl⟩ := dv
    have h1 : (3:ℤ)^(k+3)=9*3^(k+1) := by ring
    have h2 : 3*w*(3*w-3)=9*(w*(w-1)) := by ring
    rw [h1,h2] at h
    have hw := (mul_dvd_mul_iff_left (by norm_num : (9:ℤ)≠0)).mp h
    by_cases a : (3:ℤ) ∣ w
    · have d := p.pow_dvd_of_dvd_mul_right (k+1) (by omega : ¬(3:ℤ)∣w-1) hw
      obtain ⟨z,hz⟩ := d; left; exact ⟨z,by rw [hz]; ring⟩
    · obtain ⟨z,hz⟩ := p.pow_dvd_of_dvd_mul_left (k+1) a hw
      right; refine ⟨z,?_⟩; linear_combination 3*hz
  · rintro (h|h)
    · obtain ⟨w,hw⟩ := three.trans h; obtain ⟨z,hz⟩ := h
      refine ⟨z*(w-1),?_⟩; calc
        _ = (3^(k+2)*z)*(3*(w-1)) := by rw [←hz,hw]; ring
        _ = _ := by ring
    · have a := three.trans h; obtain ⟨z,hz⟩ := h
      have dv : (3:ℤ)∣v := by omega
      obtain ⟨w,hw⟩ := dv; refine ⟨w*z,?_⟩; calc
        _ = (3*w)*(3^(k+2)*z) := by rw [←hw,←hz]
        _ = _ := by ring
private abbrev M (k : ℕ) := 3^(k+2)
private lemma bound (k : ℕ) : 3<M k := by
  unfold M; have := Nat.one_le_pow k 3 (by decide); rw [pow_add]; omega
private def digit (k : ℕ) (i : Fin 2 × Fin 3) := 3*i.1.val+M k*i.2.val
private lemma small (k : ℕ) (i : Fin 2 × Fin 3) : digit k i<3^(k+3) := by
  have b := bound k; change _ < M k * 3; obtain ⟨a,d⟩ := i
  fin_cases a <;> fin_cases d <;> dsimp [digit] <;> omega
private lemma indexDigits (k v : ℕ) (hv : v < 3 ^ (k + 3)) :
    ((M k:ℤ)∣v ∨ (M k:ℤ)∣(v:ℤ)-3) ↔ ∃ i, v=digit k i := by
  have b := bound k; change v<M k*3 at hv
  have v' : (0:ℤ)≤v := by positivity
  have b' : (3:ℤ)<M k := by exact_mod_cast b
  have h' : (v:ℤ)<M k*3 := by exact_mod_cast hv
  have aux (a : Fin 2) (q : ℤ) (h : (v:ℤ)=3*(a.val:ℤ)+(M k:ℤ)*q) : ∃ i, v=digit k i := by
    have ha : (a.val:ℤ)<2 := by exact_mod_cast a.isLt
    have z : 0≤q ∧ q<3 := by
      constructor
      · by_contra! e
        have := Int.mul_le_mul_of_nonneg_left (show q≤ -1 by omega) (by positivity : (0:ℤ)≤M k)
        nlinarith
      · by_contra! e; have := Int.mul_le_mul_of_nonneg_left e (by positivity : (0:ℤ)≤M k)
        nlinarith
    refine ⟨(a,⟨q.toNat,by omega⟩),?_⟩; change v=3*a.val+M k*q.toNat
    zify; rwa [Int.toNat_of_nonneg z.1]
  constructor
  · rintro (⟨q,h⟩|⟨q,h⟩)
    · exact aux 0 q (by simpa using h)
    · apply aux 1 q; change (v:ℤ)=3*1+(M k:ℤ)*q; omega
  · rintro ⟨⟨a,d⟩,rfl⟩; fin_cases a
    · left; exact ⟨d.val,by simp [digit]⟩
    · right; exact ⟨d.val,by simp [digit]⟩
private lemma digits (k : ℕ) (x : ZMod (3 ^ (k + 3))) : x*(x-3)=0 ↔ ∃ i,x.val=digit k i := by
  have h : x*(x-3)=(((x.val:ℤ)*((x.val:ℤ)-3):ℤ):ZMod (3^(k+3))) := by push_cast; simp
  rw [h,CharP.intCast_eq_zero_iff]; push_cast; rw [classify]
  exact indexDigits k x.val x.val_lt
private noncomputable def enumerate (k : ℕ) :
    (Fin 2 × Fin 3) ≃ {u : ZMod (3^(k+3)) // u*(u-3)=0} := by
  let f (i : Fin 2 × Fin 3) : {u : ZMod (3^(k+3)) // u*(u-3)=0} :=
    ⟨digit k i,(digits k _).mpr ⟨i,ZMod.val_natCast_of_lt (small k i)⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,d⟩ ⟨a',d'⟩ h
    have eq := congrArg (fun u => ZMod.val u.val) h
    change (↑(digit k (a,d)) : ZMod (3^(k+3))).val=(↑(digit k (a',d')) : ZMod (3^(k+3))).val at eq
    rw [ZMod.val_natCast_of_lt (small ..),ZMod.val_natCast_of_lt (small ..)] at eq
    have b := bound k
    fin_cases a <;> fin_cases a' <;> fin_cases d <;> fin_cases d' <;> simp [digit] at eq ⊢ <;> omega
  · intro u; obtain ⟨i,h⟩ := (digits k u.val).mp u.prop
    exact ⟨i,Subtype.ext (by change (digit k i : ZMod (3^(k+3)))=_; rw [←h,ZMod.natCast_zmod_val])⟩

/-- The local characters with coefficients modulo the n-th power of three. -/
public abbrev Characters (n : ℕ) := Order →ₐ[ℤ_[3]] ZMod (3^n)
private lemma count (n : ℕ) :
    Nat.card (Characters (n+1)) = if n=0 then 1 else if n=1 then 3 else 6 := by
  rw [Nat.card_congr (rootsEquiv _)]
  match n with
  | 0 => rw [Nat.card_eq_fintype_card]; decide +kernel
  | 1 => rw [Nat.card_eq_fintype_card]; decide +kernel
  | k+2 => rw [Nat.card_congr (enumerate k).symm]; simp
private lemma compatible (f : ∀ n, Characters n)
    (h : ∀ m n (hm : m ≤ n), (ZMod.castHom (pow_dvd_pow 3 hm) _).comp (f n).toRingHom =
      (f m).toRingHom) : (∀ n,f n t=0) ∨ (∀ n,f n t=3) := by
  let g := PadicInt.lift h
  have rt : t*(t-3)=0 := by
    have h := (rootsEquiv Order (AlgHom.id O Order)).2
    exact h
  have root : g t*(g t-3)=0 := by
    simpa only [map_mul,map_sub,map_ofNat,map_zero] using congrArg g rt
  have spec (n : ℕ) : PadicInt.toZModPow n (g t)=f n t := by
    exact DFunLike.congr_fun (PadicInt.lift_spec h n) t
  rcases mul_eq_zero.mp root with z|z
  · left; intro n; rw [←spec,z,map_zero]
  · right; intro n; rw [←spec,sub_eq_zero.mp z,map_ofNat]
private lemma reduce (k : ℕ) (x : ZMod (3 ^ (k + 3))) (h : x * (x - 3) = 0) :
    let r := ZMod.castHom (pow_dvd_pow 3 (show k+2≤k+3 by omega)) (ZMod (3^(k+2)))
    r x=0 ∨ r x=3 := by
  obtain ⟨⟨a,d⟩,hd⟩ := (digits k x).mp h
  have e := congrArg (fun n : ℕ => (n:ZMod (3^(k+3)))) hd
  rw [ZMod.natCast_zmod_val] at e
  have zero : ((M k:ℕ):ZMod (3^(k+2)))=0 := (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
  dsimp only; rw [e,map_natCast]; unfold digit
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; rw [zero]
  fin_cases a <;> simp
private lemma distinguish (R : Type*) [CommRing R] [Algebra O R] :
    Function.Injective (fun f : Order →ₐ[O] R => f (1-t)) := by
  intro f g h; simp only [map_sub,map_one] at h
  exact QuadraticAlgebra.algHom_ext (sub_right_injective h)
end MinimalThreeLifts
open MinimalThreeLifts
attribute [local instance] MinimalThreeLifts.primeThree

/-- **Three lifts modulo nine and two infinite branches at level fifty-seven.**
For the congruent forms 57B and 57C, take the minimal local Hecke order to be
A = {(a,b) ∈ ℤ₃² : b ≡ a mod 3}. In the basis 1, t = (0,3) its equation is t(t−3)=0.
An ℤ₃-algebra map A → ℤ/3ⁿ therefore amounts to a root u(u−3)=0. For n=1 there is one;
for n=2 they are 0, 3 and 6. For n≥3 they are exactly u=3a+3ⁿ⁻¹d, a∈{0,1}, d∈{0,1,2}.
Consequently u=6 mod 9 has no lift to mod 27, and only u=0 and u=3 continue indefinitely.
Assume the type-empty modular representation over A and its Frobenius trace at 2,
(1,−2)=1−t. Distinct maps give distinct traces 1−u, hence inequivalent specializations.
This gives at least three lifts modulo nine. Exact counts of all minimal deformations require
the further hypothesis that A represents that fixed-determinant deformation problem.

Source: H. Darmon, F. Diamond and R. Taylor, *Fermat’s Last Theorem*,
[Example 3.28 and Exercise 3.29, p. 95](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf#page=95).
The classification at every depth extends the exercise. -/
public theorem three_lifts_modulo_nine_and_two_infinite_branches_at_level_fifty_seven :
    Function.Injective coordinates ∧ (∀ a b : ℤ_[3], (a,b)∈coordinates.range ↔ 3∣b-a) ∧
    coordinates QuadraticAlgebra.omega=(0,3) ∧ coordinates (1-QuadraticAlgebra.omega)=(1,-2) ∧
    (∀ n, Nat.card (Characters (n+1))=if n=0 then 1 else if n=1 then 3 else 6) ∧
    (∀ x : ZMod 9, x*(x-3)=0 ↔ x=0 ∨ x=3 ∨ x=6) ∧
    (∀ k (x : ZMod (3^(k+3))), x*(x-3)=0 ↔ ∃ i : Fin 2 × Fin 3,
      x.val=3*i.1.val+3^(k+2)*i.2.val) ∧
    (∀ k (x : ZMod (3^(k+3))), x*(x-3)=0 →
      let r := ZMod.castHom (pow_dvd_pow 3 (show k+2≤k+3 by omega)) (ZMod (3^(k+2)))
      r x=0 ∨ r x=3) ∧
    (∀ (f : ∀ n, Characters n), (∀ m n (hm : m ≤ n),
      (ZMod.castHom (pow_dvd_pow 3 hm) _).comp (f n).toRingHom=(f m).toRingHom) →
      (∀ n,f n QuadraticAlgebra.omega=0) ∨ (∀ n,f n QuadraticAlgebra.omega=3)) ∧
    (∀ a : ℤ_[3], a*(a-3)=0 ↔ a=0 ∨ a=3) ∧
    ∀ n, Function.Injective (fun f : Characters n => f (1-QuadraticAlgebra.omega)) := by
  refine ⟨injective,image,?_,?_,count,by decide +kernel,digits,reduce,compatible,?_,
    fun n => distinguish _⟩
  · rw [coords]; simp
  · rw [map_sub,map_one,coords]; change (1,1)-(0,0+3*1)=(1,(-2:O)); norm_num
  · intro a; rw [mul_eq_zero,sub_eq_zero]

end MetaMathlibExt
