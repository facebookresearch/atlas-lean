/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Artin–Schreier annihilation of logarithmic residues

In a Laurent coordinate the residue of $g^p dt/t$ is the $p$th power of the residue of
$g dt/t$. We obtain the coefficient identity by lifting a power series to characteristic zero,
where the factor $p$ in the power rule can be cancelled before reduction.

## References

* Brian Conrad, Math 249B, *Local residue pairing*, pp. 1–2,
  <https://math.stanford.edu/~conrad/249BW09Page/handouts/residue.pdf>.
-/

namespace MathlibExt.NumberTheory

open PowerSeries HahnSeries
open scoped LaurentSeries

private noncomputable def E {R : Type*} [CommRing R] (f : PowerSeries R) :=
  PowerSeries.X * PowerSeries.derivative f

private lemma ec {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    coeff n (E f) = (n:R)*coeff n f := by
  cases n with
  | zero => simp [E]
  | succ n => rw [E,coeff_succ_X_mul,coeff_derivative]; push_cast; ring

private lemma eMap {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (f : PowerSeries R) :
    (E f).map h = E (f.map h) := by ext n; simp [coeff_map,ec]

section
variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

private lemma pc (B : PowerSeries k) (n : ℕ) : coeff (p*n) (B^p)=(coeff n B)^p := by
  rw [← map_frobenius_expand p hp.out.ne_zero,coeff_map,coeff_expand_mul]; rfl

private lemma ghost (B : PowerSeries k) (n : ℕ) :
    coeff (p*n) (B^(p-1)*E B)=(coeff n (E B))^p := by
  let S := MvPolynomial ℕ ℤ
  let h : S →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) (fun i ↦ coeff i B)
  let F : PowerSeries S := PowerSeries.mk MvPolynomial.X
  have eq : F.map h=B := by
    ext i; rw [coeff_map]; dsimp only [F,h]; rw [coeff_mk,MvPolynomial.eval₂Hom_X']
  have rule : E (F^p) = (p:PowerSeries S)*(F^(p-1)*E F) := by
    rw [E,PowerSeries.derivative_pow]; dsimp only [E]; ring
  have z := congrArg (PowerSeries.coeff (R := S) (p*n)) rule
  rw [ec,coeff_natCast_mul,Nat.cast_mul,mul_assoc] at z
  have h0 : (p:S)≠0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have q := congrArg h (mul_left_cancel₀ h0 z)
  simp only [map_mul,map_natCast,← coeff_map,map_pow,eMap,eq] at q
  rw [← q,pc,ec,mul_pow]; congr 1; exact (map_natCast (frobenius k p) n).symm

private lemma multiply (C D : PowerSeries k) (h : ∀ n, coeff (p * n) C = (coeff n D) ^ p)
    (n : ℕ) (A : PowerSeries k) : coeff (p*n) (A^p*C)=(coeff n (A*D))^p := by
  let := charP_of_injective_ringHom (PowerSeries.C_injective (R := k)) p
  induction n generalizing A with
  | zero => simpa [coeff_zero_eq_constantCoeff,mul_pow] using
      congrArg ((constantCoeff A)^p * ·) (h 0)
  | succ n ih =>
    obtain ⟨U,c,eq⟩ : ∃ (U : PowerSeries k) (c : k), A=U*X+PowerSeries.C c :=
      ⟨_,_,eq_shift_mul_X_add_const A⟩
    rw [eq,add_pow_char,mul_pow,← map_pow,add_mul,add_mul,map_add,map_add,add_pow_char,
      mul_right_comm (U^p),mul_right_comm U,Nat.mul_succ,coeff_mul_X_pow,coeff_succ_mul_X,
      coeff_C_mul,coeff_C_mul,ih,← Nat.mul_succ,h (n+1),mul_pow]

end

private noncomputable def shift {k : Type*} [Field k] (a : ℤ) (F : PowerSeries k) :
    LaurentSeries k :=
  single a 1 * HahnSeries.ofPowerSeries ℤ k F

private lemma scm {k : Type*} [Field k] (i j : ℤ) (F G : PowerSeries k) :
    shift i F * shift j G = shift (i+j) (F*G) := by
  dsimp only [shift]; rw [map_mul,← one_mul (1:k),← single_mul_single]; ring

private lemma scp {k : Type*} [Field k] (i : ℤ) (F : PowerSeries k) (n : ℕ) :
    (shift i F)^n=shift ((n:ℤ)*i) (F^n) := by
  dsimp only [shift]; rw [mul_pow,single_pow,one_pow,nsmul_eq_mul,map_pow]

private lemma cs {k : Type*} [Field k] (n : ℤ) (F : PowerSeries k) :
    (HahnSeries.ofPowerSeries ℤ k F).coeff n =
      if n < 0 then 0 else PowerSeries.coeff n.toNat F := by
  cases n with
  | ofNat i => simp [ofPowerSeries_apply_coeff]
  | negSucc i =>
    rw [ofPowerSeries_apply,embDomain_of_notMem_range]
    · simp
    · rintro ⟨j,h⟩; change (j:ℤ)=_ at h; omega

private lemma dshift {k : Type*} [Field k] (i : ℤ) (F : PowerSeries k) :
    LaurentSeries.derivative k (shift i F)=shift (i-1) (PowerSeries.C (i:k)*F+E F) := by
  ext n; rw [LaurentSeries.derivative_apply,LaurentSeries.hasseDeriv_coeff]
  simp only [Nat.cast_one,Ring.choose_one_right,shift,coeff_single_mul,one_mul,cs,zsmul_eq_mul]
  rw [show n-(i-1)=n+1-i by ring]; split_ifs with h
  · simp
  · rw [map_add,coeff_C_mul,ec]; push_cast; have e : ((n+1-i).toNat : k)=(n:k)+1-i := by
      have q := congrArg (fun v : ℤ ↦ (v:k)) (Int.toNat_of_nonneg (le_of_not_gt h))
      push_cast at q; exact q
    rw [e]; ring

private lemma residueCoeffs {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (u t : LaurentSeries k) :
    ((u^p*t^(p-1))*LaurentSeries.derivative k t).coeff (-1) =
      ((u*LaurentSeries.derivative k t).coeff (-1))^p := by
  obtain ⟨a,A,rfl⟩ : ∃ a A, u=shift a A :=
    ⟨_,_,(LaurentSeries.single_order_mul_powerSeriesPart u).symm⟩
  obtain ⟨b,B,rfl⟩ : ∃ b B, t=shift b B :=
    ⟨_,_,(LaurentSeries.single_order_mul_powerSeriesPart t).symm⟩
  rw [dshift,scp,scp,scm,scm,scm]; simp only [shift,coeff_single_mul,one_mul,cs]
  have hidx : -1-((p:ℤ)*a+((p-1:ℕ):ℤ)*b+(b-1))=(p:ℤ)*(-1-(a+(b-1))) := by
    rw [Nat.cast_sub hp.out.one_le]; push_cast; ring
  rw [hidx]; let z := -1-(a+(b-1)); change (if (p:ℤ)*z<0 then _ else _)=(if z<0 then _ else _)^p
  have pp : (0:ℤ)<p := by exact_mod_cast hp.out.pos
  by_cases hz : z<0
  · simp [hz,mul_neg_of_pos_of_neg pp hz,zero_pow hp.out.ne_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr (mul_nonneg pp.le (le_of_not_gt hz)) h).elim),
      Int.toNat_mul pp.le (le_of_not_gt hz)]
    simp only [Int.toNat_natCast]
    rw [mul_assoc]; apply multiply
    intro n; rw [mul_add,map_add,map_add,add_pow_char,ghost,coeff_C_mul,mul_pow]
    congr 1; rw [mul_left_comm,coeff_C_mul,← pow_succ,Nat.sub_one_add_one hp.out.ne_zero,pc]
    congr 1; exact (map_intCast (frobenius k p) b).symm

/-- **Artin–Schreier differences annihilate the local logarithmic residue pairing.**
For a Laurent series $g$ over a finite field $k$ of characteristic $p$ and a nonzero
Laurent series $t$, the coefficient of $x^{-1}$ in $(g^p-g)t'/t$ has trace zero in
$\mathbb F_p$. The residue itself need not vanish in $k$.

Source: Brian Conrad, Math 249B, *Local residue pairing*, unnumbered main claim, pp. 1–2,
<https://math.stanford.edu/~conrad/249BW09Page/handouts/residue.pdf>. We use one Laurent
coordinate; the coefficient-lifting proof is derived here. -/
public theorem local_residue_annihilation (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k]
    [Finite k] [Algebra (ZMod p) k] (g t : LaurentSeries k) (ht : t ≠ 0) :
    Algebra.trace (ZMod p) k (((g^p-g)*LaurentSeries.derivative k t/t).coeff (-1))=0 := by
  let := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  let u := g/t
  have eq : (g^p-g)*LaurentSeries.derivative k t/t =
      (u^p*t^(p-1))*LaurentSeries.derivative k t - u*LaurentSeries.derivative k t := by
    rw [show g=u*t from (div_mul_cancel₀ g ht).symm,mul_pow,← Nat.sub_one_add_one hp.out.ne_zero,
      pow_succ t]; field_simp; ring_nf; simp
  rw [eq,HahnSeries.coeff_sub',Pi.sub_apply,residueCoeffs,map_sub,sub_eq_zero]
  let := Fintype.ofFinite k
  let e := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k
  have h (v : k) : e v=v^p := by simp [e]
  rw [← h]; apply Algebra.trace_eq_of_algEquiv

end MathlibExt.NumberTheory
