/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Signed Gauss sums for all four Dirichlet characters modulo eight -/

namespace MetaMathlibExt
open DirichletCharacter Complex

private def tbl : Fin 4 → Fin 8 → ℤ :=
  ![![0,1,0,1,0,1,0,1], ![0,1,0,-1,0,1,0,-1], ![0,1,0,-1,0,-1,0,1], ![0,1,0,1,0,-1,0,-1]]
private def row (j : Fin 4) : MulChar (ZMod 8) ℤ where
  toFun := tbl j
  map_one' := (show ∀ j, tbl j 1=1 by decide) j
  map_mul' := (show ∀ j (a b : Fin 8), tbl j (a*b)=tbl j a*tbl j b by decide +kernel) j
  map_nonunit' := (show ∀ j (a : Fin 8), ¬IsUnit (a:ZMod 8) → tbl j a=0 by decide +kernel) j
private noncomputable def ch (j : Fin 4) : DirichletCharacter ℂ 8 :=
  (row j).ringHomComp (Int.castRingHom ℂ)

private lemma tab (j : Fin 4) (a : ZMod 8) : row j a =
    (![![0,1,0,1,0,1,0,1], ![0,1,0,-1,0,1,0,-1], ![0,1,0,-1,0,-1,0,1],
      ![0,1,0,1,0,-1,0,-1]] : Fin 4 → Fin 8 → ℤ) j a := by
  rfl

private lemma classif : Function.Bijective ch := by
  have inj : Function.Injective ch := by
    intro i j H
    have he (a : ZMod 8) : row i a=row j a := by
      have K := congrArg (fun c : DirichletCharacter ℂ 8 ↦ c a) H
      change ((row i a:ℤ):ℂ)=((row j a:ℤ):ℂ) at K; exact_mod_cast K
    revert i j; exact fun i j _ h ↦ (show ∀ i j : Fin 4,
      row i 3=row j 3 → row i 5=row j 5 → i=j by decide +kernel) i j (h 3) (h 5)
  have hc := card_eq_totient_of_hasEnoughRootsOfUnity ℂ 8
  have card : Nat.card (Fin 4)=Nat.card (DirichletCharacter ℂ 8) := by rw [hc,Nat.card_fin]; decide
  exact ⟨inj,(Finite.injective_iff_surjective_of_equiv (Finite.card_eq.mp card).some).mp inj⟩

private lemma primitive (j : Fin 4) : (ch j).IsPrimitive ↔ j.val≥2 := by
  let u := ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)
  have ker : u∈(ZMod.unitsMap (by decide : 4∣8)).ker := by decide +kernel
  have equival : (ch j).IsPrimitive ↔ ¬(ch j).FactorsThrough 4 := by
    have d := conductor_dvd_level (ch j)
    change (ch j).conductor=8 ↔ _
    rw [← mem_conductorSet_iff,mem_conductorSet_iff_conductor_dvd _ (by decide : 4∣8)]
    have fin : ∀ n : Fin 9, n.val∣8 → (n.val=8 ↔ ¬n.val∣4) := by decide
    exact fin ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d
  rw [equival,factorsThrough_iff_ker_unitsMap (by decide : 4∣8)]
  have K : ∀ (i : Fin 4) (v : (ZMod 8)ˣ), i.val<2 → v∈(ZMod.unitsMap (by decide : 4∣8)).ker →
      row i v=1 := by decide +kernel
  constructor
  · intro H; by_contra! L; apply H; intro v hv; apply Units.ext
    change ((row j v:ℤ):ℂ)=1; rw [K j v L hv]; norm_num
  · intro L H; have U := congrArg Units.val ((MonoidHom.mem_ker ..).mp (H ker))
    change ((row j 5:ℤ):ℂ)=1 at U
    have R : row j 5= -1 := (show ∀ i : Fin 4, i.val≥2 → row i 5= -1 by decide +kernel) j L
    rw [R] at U; norm_num at U

private lemma values :
    gaussSum (ch 0) ZMod.stdAddChar=0 ∧ gaussSum (ch 1) ZMod.stdAddChar=0 ∧
    gaussSum (ch 2) ZMod.stdAddChar=Real.sqrt 8 ∧ gaussSum (ch 3) ZMod.stdAddChar=Real.sqrt 8*I ∧
    gaussSum (ch 1) (ZMod.stdAddChar.mulShift (2:ZMod 8))=4*I := by
  let z := ZMod.stdAddChar (1:ZMod 8)
  have phase (n : ℕ) : ZMod.stdAddChar (n:ZMod 8)=z^n := by
    simpa [z,nsmul_eq_mul] using ZMod.stdAddChar.map_nsmul_eq_pow n (1:ZMod 8)
  have zval : z=(Real.sqrt 2:ℂ)/2*(1+I) := by
    change (ZMod.toCircle 1:ℂ)=_; rw [ZMod.toCircle_apply]
    rw [show (1:ZMod 8).val=1 by decide]; push_cast
    have H : (2*(Real.pi:ℂ)*I*1/8)=(↑(Real.pi/4):ℂ)*I := by push_cast; ring
    rw [H,exp_mul_I,← ofReal_cos,← ofReal_sin,Real.cos_pi_div_four,Real.sin_pi_div_four]
    push_cast; ring
  have sq : z^2=I := by
    rw [zval]; have H : (Real.sqrt 2:ℂ)^2=2 := by norm_cast; norm_num
    linear_combination ((1+I)^2/4)*H+((1:ℂ)/2)*I_sq
  have e4 : z^4= -1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq,I_sq]
  have ev (j : Fin 4) (k : ℕ) : gaussSum (ch j) (ZMod.stdAddChar.mulShift (k:ZMod 8)) =
      ∑ a : Fin 8, (row j (a.val:ZMod 8):ℂ)*z^(k*a.val) := by
    rw [gaussSum]; change (∑ a : Fin 8, _)=_; apply Finset.sum_congr rfl; intro a _
    let b : ZMod 8 := a
    have hb : (a.val:ZMod 8)=b := ZMod.natCast_zmod_val b
    change (row j b:ℂ)*ZMod.stdAddChar ((k:ZMod 8)*b)=_
    rw [← hb,← Nat.cast_mul,phase]
  have key (j : Fin 4) : gaussSum (ch j) ZMod.stdAddChar =
      ∑ a : Fin 8, (row j (a.val:ZMod 8):ℂ)*z^a.val := by simpa using ev j 1
  have sqrt8 : (Real.sqrt 8:ℂ)=2*(Real.sqrt 2:ℂ) := by
    norm_cast; rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num),show Real.sqrt 4=2 by
      rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  have w : z*I=(Real.sqrt 2:ℂ)/2*(I-1) := by rw [zval]; linear_combination (Real.sqrt 2:ℂ)/2*I_sq
  rw [key,key,key,key,show (2:ZMod 8)=((2:ℕ):ZMod 8) by rfl,ev,sqrt8]
  simp only [Fin.sum_univ_eight]
  have h5 : z^5=-z := by rw [show (5:ℕ)=1+4 by decide,pow_add,e4]; ring
  have h7 : z^7=-(z^3) := by rw [show (7:ℕ)=3+4 by decide,pow_add,e4]; ring
  have e8 : z^8=1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,e4]; norm_num
  have h10 : z^10=z^2 := by rw [show (10:ℕ)=2+8 by decide,pow_add,e8]; ring
  have h14 : z^14=z^6 := by rw [show (14:ℕ)=6+8 by decide,pow_add,e8]; ring
  have z3 : z^3=z*I := by rw [show (3:ℕ)=1+2 by decide,pow_add,pow_one,sq]
  have z6 : z^6= -I := by rw [show (6:ℕ)=2+4 by decide,pow_add,sq,e4]; ring
  have reduce (j : Fin 4) (a : Fin 8) : (row j (a.val:ZMod 8):ℂ)=((tbl j a:ℤ):ℂ) := by
    have B : (a.val:ZMod 8)=a := ZMod.natCast_zmod_val (show ZMod 8 from a)
    rw [B]; rfl
  simp only [reduce,Fin.val_zero]
  have zero (j : Fin 4) : row j 0=0 := (show ∀ i, row i 0=0 by decide +kernel) j
  norm_num [tbl,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.isValue,zero]
  simp only [h5,h7,h10,h14,z6,z3,sq]; rw [w,zval]
  repeat' apply And.intro
  all_goals ring_nf

/-- **The signed Gauss table of the four characters modulo eight.**
There is an enumeration $\chi_0,\chi_1,\chi_2,\chi_3$ of the four complex Dirichlet characters
modulo $8$ such that each $\chi_j$ vanishes on the even residues and takes the values
$++++,\ +-+-,\ +--+,\ ++--$ on $1,3,5,7$, in that order. Moreover, $\chi_0$ is the
principal character, $\chi_1(a)=\chi_4(a \bmod 4)$, $\chi_2=\chi_8$ and $\chi_3=\chi_8'$
(Mathlib's `ZMod.χ₄`, `ZMod.χ₈` and `ZMod.χ₈'`, with integer values cast to $\mathbb{C}$).
Exactly $\chi_2$ and $\chi_3$ are primitive. Writing
$G_k(\chi)=\sum_{a \bmod 8}\chi(a)\,e^{2\pi i k a/8}$, the Gauss sums at frequency one are
$G_1(\chi_0)=G_1(\chi_1)=0$, $G_1(\chi_2)=\sqrt8$ and $G_1(\chi_3)=i\sqrt8$, and at
frequency two $G_2(\chi_1)=4i$.

Source: K. Conrad, [*Gauss and Jacobi sums on finite fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Examples 3.4 and 3.11, pp. 5, 7. -/
public theorem mod_eight_character_gauss_table : ∃ c : Fin 4 ≃ DirichletCharacter ℂ 8,
    (∀ j : Fin 4, ∀ a : ZMod 8, c j a =
      (((![![0,1,0,1,0,1,0,1], ![0,1,0,-1,0,1,0,-1], ![0,1,0,-1,0,-1,0,1],
        ![0,1,0,1,0,-1,0,-1]] : Fin 4 → Fin 8 → ℤ) j a : ℤ) : ℂ)) ∧
    c 0 = 1 ∧
    (∀ a : ZMod 8, c 1 a = (ZMod.χ₄ (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) a) : ℂ)) ∧
    (∀ a : ZMod 8, c 2 a = (ZMod.χ₈ a : ℂ)) ∧
    (∀ a : ZMod 8, c 3 a = (ZMod.χ₈' a : ℂ)) ∧
    (∀ j : Fin 4, (c j).IsPrimitive ↔ 2 ≤ j.val) ∧
    (∀ j : Fin 4, gaussSum (c j) ZMod.stdAddChar =
      (![0, 0, (Real.sqrt 8 : ℂ), Real.sqrt 8 * I] : Fin 4 → ℂ) j) ∧
    gaussSum (c 1) (ZMod.stdAddChar.mulShift (2 : ZMod 8)) = 4 * I := by
  classical
  let equiv := Equiv.ofBijective ch classif
  refine ⟨equiv,?_,?_,?_,?_,?_,primitive,?_,values.2.2.2.2⟩
  · intro i a; change ((row i a:ℤ):ℂ)=_; rfl
  · refine MulChar.ext fun u => ?_
    change ((row 0 u:ℤ):ℂ)=_
    rw [MulChar.one_apply_coe, (show ∀ v : (ZMod 8)ˣ, row 0 v=1 by decide +kernel) u]
    norm_num
  · intro a; change ((row 1 a:ℤ):ℂ)=_
    rw [(show ∀ b : ZMod 8, row 1 b=ZMod.χ₄ (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) b) by
      decide +kernel) a]
  · intro a; change ((row 2 a:ℤ):ℂ)=_
    rw [(show ∀ b : ZMod 8, row 2 b=ZMod.χ₈ b by decide +kernel) a]
  · intro a; change ((row 3 a:ℤ):ℂ)=_
    rw [(show ∀ b : ZMod 8, row 3 b=ZMod.χ₈' b by decide +kernel) a]
  · intro i; change gaussSum (ch i) _=_; fin_cases i
    exacts [values.1,values.2.1,values.2.2.1,values.2.2.2.1]

end MetaMathlibExt
