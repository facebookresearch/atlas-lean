/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three signed unit orbits for a generalized Pell equation -/

namespace MetaMathlibExt
local instance tspoanontsInst1 : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev R := Zsqrtd 19
private def u : Rˣ := Units.mkOfMulEqOne ⟨170,39⟩ ⟨170,-39⟩ (by decide)
private def reps : Fin 3 → R := ![⟨6,0⟩,⟨44,10⟩,⟨44,-10⟩]
private def signed (s : Bool) (z : R) := if s then -z else z
private def F (p : Bool × Fin 3 × ℤ) : R := signed p.1 (reps p.2.1)*↑(u^p.2.2)
private lemma norms (k : ℤ) : ((u^k).val).norm=1 := by
  have H (n : ℕ) (v : Rˣ) (h : v.val.norm=1) : (v^n).val.norm=1 := by
    induction n with
    | zero => rfl
    | succ n N => rw [pow_succ,Units.val_mul,Zsqrtd.norm_mul,N,h,one_mul]
  cases k with
  | ofNat n => exact H n u (by decide)
  | negSucc n => rw [zpow_negSucc,← inv_pow]; exact H _ u⁻¹ (by decide)
private lemma sur {z : R} (N : z.norm = 36) : ∃ p, F p=z := by
  classical
  let W (k : ℤ) := z*(u^k).val
  let P (n : ℕ) := ∃ k : ℤ, (W k).im.natAbs=n
  have ex : ∃ n, P n := ⟨_,0,rfl⟩
  obtain ⟨k,K⟩ := Nat.find_spec ex
  let w := W k
  have E : w.re^2-19*w.im^2=36 := by
    have H : w.norm=36 := by rw [show w=z*(u^k).val from rfl,Zsqrtd.norm_mul,N,norms,mul_one]
    simpa only [Zsqrtd.norm_def,pow_two,mul_assoc] using H
  have min (t : ℤ) : |w.im|≤|(W t).im| := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs]; exact_mod_cast K.trans_le
      (Nat.find_min' ex (show P (W t).im.natAbs from ⟨t,rfl⟩))
  have plus : (W (k+1)).im=170*w.im+39*w.re := by
    dsimp only [W]; rw [zpow_add,zpow_one,Units.val_mul,← mul_assoc]; change _*39+_*170=_; ring
  have minus : (W (k-1)).im=170*w.im-39*w.re := by
    dsimp only [W]; rw [zpow_sub,zpow_one,Units.val_mul,← mul_assoc]; change _*(-39)+_*170=_; ring
  have bound : |w.im|≤12 := by
    by_contra! h; have X := abs_nonneg w.re; have Y := abs_nonneg w.im
    have eq : |w.re|^2-19*|w.im|^2=36 := by simpa only [sq_abs] using E
    have sq : (13:ℤ)^2≤|w.im|^2 := pow_le_pow_left₀ (by decide) (by omega) 2
    have lo : 169*|w.im|<39*|w.re| := (sq_lt_sq₀ (by positivity) (by positivity)).mp
      (by nlinarith only [eq,sq])
    have hi : 39*|w.re|<171*|w.im| := (sq_lt_sq₀ (by positivity) (by positivity)).mp
      (by nlinarith only [eq,sq])
    have A := min (k+1); have B := min (k-1); rw [plus] at A; rw [minus] at B
    rw [le_abs] at A B; cases le_total 0 w.re <;> cases le_total 0 w.im <;>
      simp_all only [abs_of_nonneg,abs_of_nonpos] <;> omega
  have xb : |w.re|≤60 := by
    have t := pow_le_pow_left₀ (abs_nonneg w.im) bound 2; rw [sq_abs] at t
    apply (sq_le_sq₀ (abs_nonneg _) (by decide)).mp; rw [sq_abs]; nlinarith only [E,t]
  have certificate : ∀ i : Fin 121, ∀ j : Fin 25, let x := (i.val:ℤ)-60; let y := (j.val:ℤ)-12
      x^2-19*y^2=36 → ∃ s : Bool, ∃ l : Fin 3, signed s (reps l)=(⟨x,y⟩:R) := by decide +kernel
  let i : Fin 121 := ⟨(w.re+60).toNat,by rw [abs_le] at xb; omega⟩
  let j : Fin 25 := ⟨(w.im+12).toNat,by rw [abs_le] at bound; omega⟩
  obtain ⟨s,l,J⟩ := certificate i j (by
    change ((w.re+60).toNat-60:ℤ)^2-19*((w.im+12).toNat-12:ℤ)^2=36
    rw [abs_le] at xb bound; simpa only [Int.toNat_of_nonneg (by omega : 0≤w.re+60),
      Int.toNat_of_nonneg (by omega : 0≤w.im+12),add_sub_cancel_right] using E)
  have eq : signed s (reps l)=w := by
    rw [abs_le] at xb bound; simpa only [i,j,Int.toNat_of_nonneg (by omega : 0≤w.re+60),
      Int.toNat_of_nonneg (by omega : 0≤w.im+12),add_sub_cancel_right] using J
  refine ⟨(s,l,-k),?_⟩; change signed s (reps l)*↑(u^(-k))=z
  rw [eq]; change z*↑(u^k)*↑(u^(-k))=z; rw [mul_assoc,← Units.val_mul,← zpow_add]; simp
private def ev (b : Bool) : R →+* ZMod 3 := Zsqrtd.lift
  ⟨if b then 1 else -1,by cases b <;> decide⟩
private lemma inj : Function.Injective F := by
  rintro ⟨s,i,k⟩ ⟨t,j,l⟩ E
  have zero (b : Bool) (s : Bool) (i : Fin 3) (k : ℤ) : ev b (F (s,i,k))=0 ↔ ev b (reps i)=0 := by
    have U : ev b ((u^k).val)≠0 := ((u^k).isUnit.map (ev b)).ne_zero
    cases s <;> simp [F,signed,map_mul,mul_eq_zero,U]
  have same (b : Bool) : (ev b (reps i)=0 ↔ ev b (reps j)=0) := by
    rw [← zero b s i k,← zero b t j l,E]
  have sep : ∀ i j : Fin 3, (∀ b : Bool, ev b (reps i)=0 ↔ ev b (reps j)=0) → i=j := by
    decide +kernel
  obtain rfl := sep i j same
  let f := Zsqrtd.toReal (d:=19) (by decide)
  have ugt : 1<f u.val := by
    rw [Zsqrtd.toReal_apply]; change 1<(170:ℝ)+39*Real.sqrt 19
    linarith [Real.sqrt_nonneg 19]
  have gt : 0<f (reps i) := by
    have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤19); have h := Real.sqrt_nonneg 19
    fin_cases i <;> rw [Zsqrtd.toReal_apply] <;> norm_num [reps] <;> nlinarith
  have val (n : ℤ) : f ((u^n).val)=(f u.val)^n := by
    calc f ((u^n).val) = ((Units.map f.toMonoidHom (u^n)).val) := rfl
         _ = _ := by rw [map_zpow,Units.val_zpow_eq_zpow_val]; rfl
  have S := congrArg f E; change f (signed s (reps i)*_)=f (signed t (reps i)*_) at S
  rw [map_mul,map_mul,val,val] at S
  have P := zpow_pos (lt_trans zero_lt_one ugt) k; have Q := zpow_pos (lt_trans zero_lt_one ugt) l
  cases s <;> cases t <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,map_neg] at S
  all_goals first | exact (False.elim (by nlinarith only [S,mul_pos gt P,mul_pos gt Q]))
                  | congr 2; apply (zpow_right_strictMono₀ ugt).injective; nlinarith [S]

/-- **Three representatives suffice, without repetitions, for norm thirty-six over nineteen.**
An arbitrary integral solution has exactly one sign, seed and integer exponent in the
three families with seeds $6,44+10\sqrt{19},44-10\sqrt{19}$ and unit $170+39\sqrt{19}$.

Source: K. Conrad, [*Pell’s equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
Example 4.3, p. 8. The separation by the two residues above three is derived here. -/
public theorem three_signed_pell_orbits_at_nineteen_of_norm_thirty_six :
    let u : (Zsqrtd 19)ˣ := Units.mkOfMulEqOne ⟨170,39⟩ ⟨170,-39⟩ (by decide)
    let r : Fin 3 → Zsqrtd 19 := ![⟨6,0⟩,⟨44,10⟩,⟨44,-10⟩]
    (∀ z : Zsqrtd 19, z.norm=36 ↔ ∃! p : Bool × Fin 3 × ℤ,
      (if p.1 then -r p.2.1 else r p.2.1)*↑(u^p.2.2)=z) ∧
    r 2*u.val=⟨70,16⟩ := by
  refine ⟨?_,by decide⟩; intro z; change z.norm=36 ↔ ∃! p, F p=z
  constructor
  · exact fun H ↦ inj.existsUnique_of_mem_range (sur H)
  · rintro ⟨⟨s,i,k⟩,rfl,_⟩; change (signed s (reps i)*↑(u^k)).norm=36
    rw [Zsqrtd.norm_mul,norms,mul_one]; cases s <;> fin_cases i <;> decide

end MetaMathlibExt
