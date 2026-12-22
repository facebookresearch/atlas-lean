/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.NumberTheory.Padics.AddChar
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

open Filter Finset
open scoped Topology

namespace MetaMathlibExt
namespace OppositeBinomialRoots

local instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev Z := ℤ_[7]
private abbrev K := ℚ_[7]
private abbrev F := ZMod 7

private noncomputable def invNat (n : ℕ) (hn : Nat.Coprime 7 n) : Z :=
  ↑((PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hn)).unit⁻¹ : Zˣ)

private lemma inv_id (n : ℕ) (hn : Nat.Coprime 7 n) : (n : Z)*invNat n hn = 1 := by
  let h : IsUnit (n:Z) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hn)
  change (n:Z) * (↑h.unit⁻¹ : Z) = _
  exact h.unit.mul_inv

private noncomputable abbrev A := invNat 2 (by decide)
private noncomputable abbrev B := invNat 9 (by decide)
private noncomputable abbrev step := 7*B
private noncomputable abbrev red : Z →+* F := PadicInt.toZMod
private noncomputable def term (j : ℕ) : ℚ := Ring.choose (1/2 : ℚ) j * (7/9)^j

private lemma coe_inv (n : ℕ) (h : Nat.Coprime 7 n) : ((invNat n h : Z) : K) = (n:K)⁻¹ := by
  have he := congrArg (fun z : Z => (z : K)) (inv_id n h)
  simp only [PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_one] at he
  exact eq_inv_of_mul_eq_one_right he

private lemma real_sum : HasSum (fun j => (term j : ℝ)) (4/3 : ℝ) := by
  have h := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1/2 : ℝ))
  have hs := h.hasSum (y := (7/9 : ℝ)) (by norm_num [Metric.mem_eball,edist_dist,Real.dist_eq])
  have hr : ((1:ℝ)+7/9)^(1/2:ℝ) = 4/3 := by
    rw [← Real.sqrt_eq_rpow]; norm_num
  rw [zero_add,hr] at hs
  convert hs using 1
  funext j
  rw [binomialSeries_apply]
  have H := Ring.map_choose (Rat.castHom ℝ) (1/2:ℚ) j
  simpa [term, Rat.cast_mul, smul_eq_mul, H] using
    congrArg (fun z : ℝ => z*(7/9)^j) H

private lemma summ (offset : ℕ) : Summable (fun j => Ring.choose A (offset+j)*step^j) := by
  apply Summable.of_norm_bounded (g := fun j => (1/7:ℝ)^j)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  intro j
  rw [norm_mul,norm_pow]
  have h : ‖step‖ ≤ 1/7 := by
    rw [show step = (7:Z)*B from rfl,norm_mul,show ‖(7:Z)‖ = (7:ℝ)⁻¹ from PadicInt.norm_p]
    exact (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one B) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity)).trans
    (by simpa using pow_le_pow_left₀ (norm_nonneg _) h j)

private noncomputable def tail (n : ℕ) : Z := ∑' j, Ring.choose A (n+j)*step^j

private lemma rec_tail (n : ℕ) : tail n = Ring.choose A n + step*tail (n+1) := by
  have h := (summ n).tsum_eq_zero_add
  unfold tail
  rw [h]; simp only [Nat.add_zero,pow_zero,mul_one]
  congr 1
  rw [← (summ (n+1)).tsum_mul_left step]
  apply tsum_congr; intro i
  rw [show n+(i+1)=n+1+i by omega,pow_succ]; ring

private lemma red_tail (n : ℕ) : red (tail n) = red (Ring.choose A n) := by
  rw [rec_tail,map_add,map_mul]
  have h : red step=0 := by
    rw [show step = 7*B from rfl,map_mul,map_ofNat,show (7:F)=0 by decide,zero_mul]
  simp [h]

private lemma sq_tail : tail 0 ^ 2 = 1+step := by
  have nlt : ‖step‖ < 1 := by
    calc
      _ = (7:ℝ)⁻¹ * ‖B‖ := by
        rw [show step = (7:Z)*B from rfl,norm_mul]
        rw [show ‖(7:Z)‖ = (7:ℝ)⁻¹ from PadicInt.norm_p]
      _ ≤ (7:ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
      _ < 1 := by norm_num
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one nlt
  let χ := PadicInt.addChar_of_value_at_one (p:=7) step h
  have hA : A+A=1 := by
    have hh := inv_id 2 (by decide)
    change (2:Z)*A=1 at hh
    linear_combination hh
  have ev : χ A = tail 0 := by
    change PadicInt.mahlerSeries (step^·) A = _
    rw [PadicInt.mahlerSeries_apply h]
    simp only [tail,zero_add,mahler_apply,smul_eq_mul]
  rw [← ev,sq,← χ.map_add_eq_mul,hA,PadicInt.addChar_of_value_at_one_def]

private lemma chosen : (tail 0 : K) = -4/3 := by
  have h := congrArg (fun z : Z => (z:K)) sq_tail
  simp only [PadicInt.coe_pow,PadicInt.coe_add,PadicInt.coe_one,step,PadicInt.coe_mul,
    B,coe_inv] at h
  change (tail 0 : K)^2 = 1 + (7:K)*(9:K)⁻¹ at h
  have H : (tail 0 : K)^2 = (4/3:K)^2 := h.trans (by norm_num)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ H with eq | eq
  · have hh : 3 * tail 0 = (4:Z) := by
      apply Subtype.ext
      change (3:K)*(tail 0:K)=4
      rw [eq]; norm_num
    have hrs := congrArg red hh
    rw [map_mul,map_ofNat,map_ofNat,red_tail,Ring.choose_zero_right,map_one,mul_one] at hrs
    exact (by decide : (3:F) ≠ 4) hrs |>.elim
  · simpa [neg_div] using eq

private lemma cast_term (j : ℕ) : (term j : K) = ((Ring.choose A j * step^j : Z) : K) := by
  simp only [term,Rat.cast_mul,Rat.cast_pow,PadicInt.coe_mul,PadicInt.coe_pow]
  have h := Ring.map_choose (Rat.castHom K) (1/2:ℚ) j
  have h' := Ring.map_choose (algebraMap Z K : Z →+* K) A j
  change ((Ring.choose (1/2:ℚ) j : ℚ) : K) = Ring.choose _ j at h
  change ((Ring.choose A j : Z) : K) = Ring.choose (A : K) j at h'
  rw [h,h']
  change Ring.choose (((1/2:ℚ):K)) j * (((7/9:ℚ):K))^j =
    Ring.choose ((invNat 2 _ : Z):K) j * ((7:K)*((invNat 9 _ : Z):K))^j
  simp [coe_inv,div_eq_mul_inv]

private lemma p_sum : HasSum (fun j => (term j : K)) (-4/3 : K) := by
  have h := (summ 0).hasSum.map (algebraMap Z K : Z →+* K).toAddMonoidHom continuous_subtype_val
  rw [← chosen]; simp_rw [cast_term]
  change HasSum (fun j => ((Ring.choose A (0+j)*step^j : Z) : K)) (tail 0 : K) at h
  simpa only [zero_add] using h

private lemma initial_sum (n : ℕ) :
    tail 0 = (∑ i ∈ range n, Ring.choose A i * step^i) + step^n*tail n := by
  induction n with
  | zero => simp
  | succ n ih => nth_rw 1 [ih]; rw [rec_tail n,sum_range_succ,pow_succ]; ring

private lemma red_eq (z t : Z) : red z = red t ↔ ‖z-t‖ ≤ (7:ℝ)⁻¹ := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p]
  simpa using (PadicInt.norm_le_pow_iff_mem_span_pow (z-t) 1).symm

private lemma lucas_digit (a : ℕ) (ha : a < 7) (n : ℕ) (t : Z) :
    red (Ring.choose ((a:Z)+7*t) n) = (a.choose (n%7) : F)*red (Ring.choose t (n/7)) := by
  let f (x : Z) := Ring.choose ((a:Z)+7*x) n
  let g (x : Z) := (a.choose (n%7) : Z)*Ring.choose x (n/7)
  have cont (m : ℕ) := PadicInt.continuous_choose (p:=7) m
  have C : IsClosed {x | ‖f x-g x‖ ≤ (7:ℝ)⁻¹} := by
    apply isClosed_le _ continuous_const
    exact (((cont n).comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      (continuous_const.mul (cont _))).norm
  have all (i : ℕ) : ‖f i-g i‖ ≤ (7:ℝ)⁻¹ := by
    apply (red_eq _ _).mp
    simp only [f,g,← Nat.cast_ofNat (R := Z),← Nat.cast_mul,← Nat.cast_add,Ring.choose_natCast,
      map_natCast]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=7) (n:=a+7*i) (k:=n)
    have h₁ : (a+7*i)%7=a := by omega
    have h₂ : (a+7*i)/7=i := by omega
    rw [h₁,h₂] at h
    exact (ZMod.natCast_eq_natCast_iff ..).mpr h
  have hh : t ∈ closure (Set.range fun i : ℕ => (i:Z)) := PadicInt.denseRange_natCast t
  have := (closure_minimal (Set.range_subset_iff.mpr all) C) hh
  simpa [f,g] using (red_eq _ _).mpr this

/-- Lucas product for the requested low digit bound and subsequent upper digits three. -/
@[expose] public def digits : ℕ → ℕ → ℕ → ZMod 7
  | 0, _, _ => 1
  | r+1, h, n => (h.choose (n%7) : ZMod 7) * digits r 3 (n/7)

private lemma lucas (r h n : ℕ) (hh : h = 3 ∨ h = 4) (hn : n < 7 ^ r) :
    red (Ring.choose (if h=4 then A else -A) n) = digits r h n := by
  induction r generalizing h n with
  | zero =>
    obtain rfl : n=0 := by simpa using hn
    simp [digits]
  | succ r ih =>
    have he : (if h=4 then A else -A) = (h:Z)+7*(-A) := by
      have hA := inv_id 2 (by decide); change (2:Z)*A=1 at hA
      rcases hh with rfl|rfl
      · norm_num; linear_combination 3*hA
      · norm_num; linear_combination 4*hA
    rw [he,lucas_digit h (by omega),digits]
    congr 1
    simpa using ih 3 (n/7) (Or.inl rfl) (by rw [pow_succ] at hn; omega)

/-- Every one of the first digits lies within the successive upper bounds. -/
@[expose] public def good : ℕ → ℕ → ℕ → Prop
  | 0,_,_ => True
  | r+1,h,n => n%7 ≤ h ∧ good r 3 (n/7)

private instance decGood (r h n : ℕ) : Decidable (good r h n) := by
  induction r generalizing h n with
  | zero => exact isTrue trivial
  | succ r ih => let previous := ih 3 (n/7); exact inferInstanceAs (Decidable (_ ∧ good r 3 (n/7)))

private lemma good_iff (r h n : ℕ) (hh : h = 3 ∨ h = 4) : digits r h n ≠ 0 ↔ good r h n := by
  induction r generalizing h n with
  | zero => simp [digits,good]
  | succ r ih =>
    rw [digits,good,mul_ne_zero_iff,ih 3 _ (Or.inl rfl)]
    have H := (by decide +kernel : ∀ b : Fin 7, ∀ a : Fin 5,
      (a.val.choose b.val : F) ≠ 0 ↔ b.val ≤ a.val)
      ⟨n%7,Nat.mod_lt _ (by decide)⟩ ⟨h,by omega⟩
    rw [H]

private lemma census (r h : ℕ) (hh : h = 3 ∨ h = 4) :
    Nat.card {n : Fin (7^(r+1)) // good (r+1) h n.val} = (h+1)*4^r := by
  classical
  let E (s a : ℕ) (ha : a < 7) : {n : Fin (7^(s+1)) // good (s+1) a n.val} ≃
      Fin (a+1) × {t : Fin (7^s) // good s 3 t.val} := {
    toFun n := (⟨n.val.val%7,by have := n.2.1; omega⟩,
      ⟨⟨n.val.val/7,by have hl : n.val.val < 7^s*7 := (pow_succ 7 s) ▸ n.val.isLt; omega⟩,n.2.2⟩)
    invFun x := ⟨⟨x.1.val+7*x.2.val.val,by
      have := x.1.isLt; have := x.2.val.isLt; rw [pow_succ]; omega⟩,
      by change (x.1.val+7*x.2.val.val)%7 ≤ a ∧ good s 3 ((x.1.val+7*x.2.val.val)/7)
         have := x.1.isLt
         exact ⟨by omega,by
           simpa only [show (x.1.val+7*x.2.val.val)/7=x.2.val.val by omega] using x.2.2⟩⟩
    left_inv n := Subtype.ext (Fin.ext (by simp; omega))
    right_inv x := Prod.ext (Fin.ext (by have := x.1.isLt; simp; omega))
      (Subtype.ext (Fin.ext (by have := x.1.isLt; simp; omega))) }
  rw [Nat.card_congr (E r h (by omega)),Nat.card_prod,Nat.card_fin]
  congr 1
  induction r with
  | zero => change Nat.card {n : Fin 1 // True} = 1; simp
  | succ r ih =>
    rw [Nat.card_congr (E r 3 (by decide)),Nat.card_prod,Nat.card_fin,ih,pow_succ]; ring

private lemma tail_data (n : ℕ) :
    ((((-4/3 : ℚ) - ∑ j ∈ range n, term j) / 7^n : ℚ) : K) = (B^n*tail n : Z) := by
  have h := congrArg (fun z : Z => (z:K)) (initial_sum n)
  change (tail 0:K) = ((∑ i ∈ range n, Ring.choose A i*step^i : Z):K) + (step:K)^n*(tail n:K) at h
  rw [chosen] at h
  simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_sum,
    cast_term,PadicInt.coe_mul,PadicInt.coe_pow]
  rw [div_eq_iff (pow_ne_zero n (by norm_num))]
  have he : ((∑ i ∈ range n, Ring.choose A i*step^i : Z):K) =
      ∑ i ∈ range n, ((Ring.choose A i*step^i : Z):K) := map_sum (algebraMap Z K) _ _
  rw [he] at h
  change -4/3 = _ + ((7:K)*(B:K))^n*(tail n:K) at h
  rw [mul_pow] at h
  simp only [PadicInt.coe_mul,PadicInt.coe_pow] at h
  linear_combination h

private lemma digit_value (n r : ℕ) (hn : n < 7 ^ r) :
    red (B^n*tail n) = (9:F)⁻¹^n*digits r 4 n := by
  have h9 := congrArg red (inv_id 9 (by decide))
  change red ((9:Z)*B)=red 1 at h9
  rw [map_mul,map_one,map_ofNat] at h9
  have hh : red (Ring.choose A n) = digits r 4 n := by simpa using lucas r 4 n (Or.inr rfl) hn
  rw [map_mul,map_pow,red_tail,hh,eq_inv_of_mul_eq_one_right h9]

private lemma good_error (r n : ℕ) (hn : n < 7 ^ r) :
    ‖(((-4/3 : ℚ) - ∑ j ∈ range n, term j : ℚ) : K)‖ = (7:ℝ)⁻¹^n ↔ good r 4 n := by
  have ht := tail_data n
  rw [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,div_eq_iff (pow_ne_zero n (by norm_num))] at ht
  rw [ht,norm_mul,norm_pow,show ‖(7:K)‖ = (7:ℝ)⁻¹ from Padic.norm_p]
  have hnorm : ‖((B^n *tail n : Z):K)‖ = 1 ↔ red (B^n*tail n) ≠ 0 := by
    rw [← PadicInt.norm_def, ← PadicInt.isUnit_iff]
    change _ ↔ ¬ red _ = 0
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod]
    simp
  rw [mul_eq_right₀ (by positivity),hnorm,digit_value _ _ hn,mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ (inv_ne_zero (by decide : (9:F) ≠ 0))),good_iff _ _ _ (Or.inr rfl)]

private lemma single_high (k : ℕ) : digits (k+1) 3 (7^k) = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [digits,pow_succ,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide : 0<7)]
    simpa using ih

private lemma special (k : ℕ) (hk : 0 < k) : red (B^(7^k)*tail (7^k)) = 5 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [digit_value _ (l+2) (by exact Nat.pow_lt_pow_right (by decide : 1<7) (by omega))]
  have powr (j : ℕ) : (9:F)⁻¹^(7^j) = (9:F)⁻¹ := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,ih]; decide +kernel
  rw [powr,digits,pow_succ,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide : 0<7),single_high]
  decide +kernel

end OppositeBinomialRoots

open OppositeBinomialRoots in
/-- **Opposite real and seven-adic binomial roots, with sharp truncation digits.**
The rational series with nth term the binomial coefficient one-half choose n times (7/9)ⁿ has
real sum 4/3 and seven-adic sum −4/3. After the first N terms, divide the seven-adic error by
7ᴺ. The result is integral. Its residue modulo seven is 9⁻ᴺ times the product of one small
binomial coefficient per base-seven digit of N: the upper index is four for the units digit and
three thereafter, and the lower index is the digit. The error has norm exactly 7⁻ᴺ when every
digit is within its bound. For r≥1 exactly 5·4ʳ⁻¹ indices below 7ʳ attain this norm. At N=7ᵏ
with k≥1 the normalized error has residue five.

Source: Matthew Baker, *Algebraic Number Theory: Course Notes* (2022),
[Exercise 5.43, p. 132](https://drive.google.com/file/d/1WzKMLX5rb9INEYkSiaNHXjw6TZYHwWEV/view#page=138).
The exercise asks for the two limits. The error digits and the count of sharp truncations are
derived here. -/
public theorem opposite_real_and_seven_adic_binomial_roots_with_sharp_truncation :
    letI binarySeriesPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
    let a (j : ℕ) := Ring.choose (1/2 : ℚ) j * (7/9)^j
    let err (n : ℕ) := (-4/3 : ℚ) - ∑ j ∈ range n, a j
    HasSum (fun j => (a j : ℝ)) (4/3 : ℝ) ∧ HasSum (fun j => (a j : ℚ_[7])) (-4/3 : ℚ_[7]) ∧
      (∀ r n : ℕ, n < 7 ^ r → ∃ z : ℤ_[7], (z : ℚ_[7]) = ((err n / 7^n : ℚ) : ℚ_[7]) ∧
        PadicInt.toZMod z = (9 : ZMod 7)⁻¹^n * digits r 4 n ∧
        (‖(err n : ℚ_[7])‖ = (7:ℝ)⁻¹^n ↔ good r 4 n)) ∧
      (∀ r : ℕ, Nat.card {n : Fin (7^(r+1)) // ‖(err n.val : ℚ_[7])‖ = (7:ℝ)⁻¹^n.val} = 5*4^r) ∧
      ∀ k : ℕ, 0 < k → ∃ z : ℤ_[7], (z : ℚ_[7]) = ((err (7^k) / 7^(7^k) : ℚ) : ℚ_[7]) ∧
        PadicInt.toZMod z = 5 := by
  refine ⟨real_sum,p_sum,fun r n hn => ⟨_,(tail_data n).symm,digit_value n r hn,good_error r n hn⟩,
    fun r => ?_,fun k hk => ⟨_,(tail_data _).symm,special k hk⟩⟩
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun (n : Fin (7^(r+1))) =>
    good_error (r+1) n n.isLt)).trans (census r 4 (Or.inr rfl))

end MetaMathlibExt
