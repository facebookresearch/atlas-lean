/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace MetaMathlibExt
namespace LenstraRoots
open Finset Polynomial Matrix
public abbrev E := Fin 21
public abbrev V := Fin 10
private abbrev J := Fin 12
public def r (i : E) : V := ⟨i.val % 3, by omega⟩
public def c (i : E) : V := ⟨3 + i.val % 7, by omega⟩
public def diff (p : V → ℚ) (i : E) := p (r i) - p (c i)
public def relation (z : ℂ) (a : E → ℚ) := ∑ i, (a i : ℂ)*z^i.val = 0
private noncomputable def form {n : ℕ} (a : Fin n → ℚ) : ℚ[X] := ∑ i, C (a i)*X^i.val
private lemma coeff_form {n : ℕ} (a : Fin n → ℚ) (i : Fin n) : (form a).coeff i.val = a i := by
  simp only [form,Polynomial.finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj]; simp
private lemma deg_form {n : ℕ} (a : Fin (n + 1) → ℚ) : (form a).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro m hm
  simp only [form,Polynomial.finsetSum_coeff,coeff_C_mul_X_pow]
  apply sum_eq_zero; intro i _; have h := i.isLt
  simp [show m ≠ i.val by omega]
private lemma independent (z : ℂ) (hz : IsPrimitiveRoot z 21) (v : J → ℚ)
    (h : ∑ j, (v j : ℂ) * z ^ j.val = 0) : v = 0 := by
  have ev : aeval z (form v)=0 := by simpa [form] using h
  have dv := minpoly.dvd ℚ z ev
  have zero : form v=0 := by
    by_contra ne; have b := natDegree_le_of_dvd dv ne
    rw [←cyclotomic_eq_minpoly_rat hz (by decide),natDegree_cyclotomic] at b
    have dim : Nat.totient 21=12 := by decide
    rw [dim] at b; have t := deg_form (n := 11) v; omega
  funext j; rw [←coeff_form v j,zero]; rfl
private instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
private lemma cycloQ : cyclotomic 21 ℚ = (0+1-X+X^3-X^4+X^6-X^8+X^9-X^11+X^12) := by
  apply mul_right_cancel₀ (cyclotomic_ne_zero 3 ℚ)
  rw [show 21=3*7 by decide,←cyclotomic_expand_eq_cyclotomic_mul (by decide : Nat.Prime 7)
    (by decide : ¬7 ∣ 3),cyclotomic_prime]
  simp [Finset.sum_range_succ]; ring
private lemma rootEq (z : ℂ) (hz : IsPrimitiveRoot z 21) :
    (0+1-z+z^3-z^4+z^6-z^8+z^9-z^11+z^12)=0 := by
  have h := minpoly.aeval ℚ z; rw [←cyclotomic_eq_minpoly_rat hz (by decide),cycloQ] at h
  simpa using h
private def coords0 : Fin 21 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0,
    0, 1, 1]
private def coords1 : Fin 21 → ℚ := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0,
    0, -1, 0]
private def coords2 : Fin 21 → ℚ := ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0,
    0, 0, -1]
private def coords3 : Fin 21 → ℚ := ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, -1,
    0, 1, 1]
private def coords4 : Fin 21 → ℚ := ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    -1, -1, 0]
private def coords5 : Fin 21 → ℚ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    -1, -1]
private def coords6 : Fin 21 → ℚ := ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0,
    0, 1, 0]
private def coords7 : Fin 21 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0,
    0, 0, 1]
private def coords8 : Fin 21 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, -1, 0, 0,
    0, -1, -1]
private def coords9 : Fin 21 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, -1, 0,
    0, 1, 0]
private def coords10 : Fin 21 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, -1,
    0, 0, 1]
private def coords11 : Fin 21 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0,
    -1, -1, -1]
private def coords : Matrix (Fin 12) (Fin 21) ℚ := ![coords0, coords1, coords2, coords3,
    coords4, coords5, coords6, coords7, coords8, coords9, coords10, coords11]
private def potential0 : Fin 21 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
private def potential1 : Fin 21 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
private def potential2 : Fin 21 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0]
private def potential3 : Fin 21 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
private def potential4 : Fin 21 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0,
    0, 0, 0, 0]
private def potential5 : Fin 21 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]
private def potential6 : Fin 21 → ℚ := ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]
private def potential7 : Fin 21 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    -1, 0, 0]
private def potential8 : Fin 21 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0,
    0, 0, 0, 0]
private def potential9 : Fin 21 → ℚ := ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]
private def potential : Matrix (Fin 10) (Fin 21) ℚ := ![potential0, potential1, potential2,
    potential3, potential4, potential5, potential6, potential7, potential8, potential9]
private def remap0 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def remap1 : Fin 12 → ℚ := ![1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]
private def remap2 : Fin 12 → ℚ := ![1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0]
private def remap3 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def remap4 : Fin 12 → ℚ := ![1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0]
private def remap5 : Fin 12 → ℚ := ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
private def remap6 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def remap7 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def remap8 : Fin 12 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private def remap9 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def remap10 : Fin 12 → ℚ := ![1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0]
private def remap11 : Fin 12 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private def remap12 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def remap13 : Fin 12 → ℚ := ![1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0]
private def remap14 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def remap15 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def remap16 : Fin 12 → ℚ := ![1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0]
private def remap17 : Fin 12 → ℚ := ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
private def remap18 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def remap19 : Fin 12 → ℚ := ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]
private def remap20 : Fin 12 → ℚ := ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]
private def remap : Matrix (Fin 21) (Fin 12) ℚ := ![remap0, remap1, remap2, remap3, remap4,
    remap5, remap6, remap7, remap8, remap9, remap10, remap11, remap12, remap13, remap14,
      remap15, remap16, remap17, remap18, remap19, remap20]
private def incidence : Matrix E V ℚ := fun i j =>
  (if j=r i then 1 else 0) - (if j=c i then 1 else 0)
private lemma inc (p : V → ℚ) : incidence *ᵥ p = diff p := by
  funext i; simp [Matrix.mulVec,dotProduct,incidence,sub_mul,Finset.sum_sub_distrib,ite_mul,diff]
private lemma proj : incidence*potential + remap*coords = 1 := by
  ext i j
  have h := (by decide +kernel : ∀ i j : Fin 21,
    (∑ k : Fin 10, incidence i k*potential k j) + (∑ k : Fin 12, remap i k*coords k j) =
      (if i=j then (1:ℚ) else 0)) i j
  simpa [Matrix.mul_apply,Matrix.one_apply] using h
private lemma kernelEq : coords*incidence = 0 := by
  apply Matrix.ext; exact (by decide +kernel : ∀ i : J, ∀ j : V, (coords*incidence) i j = 0)
private lemma rem_pow (z : ℂ) (hz : IsPrimitiveRoot z 21) (i : E) :
    z^i.val = ∑ j : J, (coords j i : ℂ)*z^j.val := by
  have h := rootEq z hz
  fin_cases i <;> norm_num [coords,coords0,coords1,coords2,coords3,coords4,coords5,coords6,
    coords7,coords8,coords9,coords10,coords11,Fin.sum_univ_succ]
  all_goals first
    | linear_combination (0+1)*h
    | linear_combination (0+1+z)*h
    | linear_combination (0+1+z+z^2)*h
    | linear_combination (0+z+z^2+z^3)*h
    | linear_combination (0+z^2+z^3+z^4)*h
    | linear_combination (0+z^3+z^4+z^5)*h
    | linear_combination (0+z^4+z^5+z^6)*h
    | linear_combination (0-1+z^5+z^6+z^7)*h
    | linear_combination (0-1-z+z^6+z^7+z^8)*h
private lemma coordinateTest (z : ℂ) (hz : IsPrimitiveRoot z 21) (a : E → ℚ) :
    relation z a ↔ coords *ᵥ a=0 := by
  have eq : ∑ i : E, (a i : ℂ)*z^i.val = ∑ j : J, ((coords *ᵥ a) j : ℂ)*z^j.val := by
    calc
      _ = ∑ i : E, ∑ j : J, (a i : ℂ)*((coords j i : ℂ)*z^j.val) := by
        apply sum_congr rfl; intro i _; rw [←mul_sum,←rem_pow z hz]
      _ = _ := by rw [Finset.sum_comm]; apply sum_congr rfl; intro j _
                  simp [Matrix.mulVec,dotProduct,mul_left_comm,mul_comm,Finset.mul_sum]
  unfold relation; rw [eq]; constructor
  · apply independent z hz
  · intro h; simp [h]
private lemma gradients (z : ℂ) (hz : IsPrimitiveRoot z 21) (a : E → ℚ) :
    relation z a ↔ ∃ p, a=diff p := by
  rw [coordinateTest z hz]; constructor
  · intro h; refine ⟨potential *ᵥ a,?_⟩
    have e := congrArg (fun M : Matrix E E ℚ => M *ᵥ a) proj
    simp only [Matrix.add_mulVec,←Matrix.mulVec_mulVec,h,Matrix.mulVec_zero,add_zero,
      Matrix.one_mulVec,inc] at e; exact e.symm
  · rintro ⟨p,rfl⟩; rw [←inc,Matrix.mulVec_mulVec,kernelEq,Matrix.zero_mulVec]
public abbrev Mask := Fin 512
public def side (m : Mask) (v : V) := v.val != 0 && m.val.testBit (v.val-1)
public def crossing (m : Mask) (i : E) := side m (r i) != side m (c i)
public def cut (m : Mask) := univ.filter (fun i : E => crossing m i)
public def sign (m : Mask) := diff (fun j => if side m j then 1 else 0)
public def supp (a : E → ℚ) := univ.filter (fun i => a i ≠ 0)
public def primitive (z : ℂ) (S : Finset E) := S.Nonempty ∧
  (∃ a, relation z a ∧ supp a=S) ∧
  ∀ a, relation z a → (supp a).Nonempty → supp a ⊆ S → supp a=S
public def connected (m : Mask) (t : Bool) :=
  (∃ v : V, side m v = t) ∧ ((∀ u v : V, side m u = t → side m v = t → u = v) ∨
    (∃ u : V, u.val<3 ∧ side m u=t) ∧ ∃ v : V, 3 ≤ v.val ∧ side m v=t)
public def good (m : Mask) := connected m false ∧ connected m true
private lemma signMem (m : Mask) : supp (sign m)=cut m := by
  apply Finset.ext; intro i
  rw [supp,cut,Finset.mem_filter,Finset.mem_filter]
  simp only [mem_univ,true_and,sign,diff,crossing]
  cases side m (r i) <;> cases side m (c i) <;> norm_num
private lemma incident : ∀ u v : V, u.val < 3 → 3 ≤ v.val → ∃ i : E, r i=u ∧ c i=v := by
  decide +kernel
private lemma fixedSide {m : Mask} {t : Bool} (hc : connected m t) (p : V → ℚ)
    (sub : supp (diff p) ⊆ cut m) : ∃ A : ℚ, ∀ v, side m v=t → p v=A := by
  obtain ⟨⟨a,ha⟩,one|⟨⟨u,hu,su⟩,v,hv,sv⟩⟩ := hc
  · exact ⟨p a,fun j hj => congrArg p (one j a hj ha)⟩
  · have adjacent (x y : V) (lx : x.val<3) (ry : 3 ≤ y.val) (sx : side m x=t) (sy : side m y=t) :
        p x=p y := by
      obtain ⟨i,hr,he⟩ := incident x y lx ry
      have e : i ∉ cut m := by simp [cut,crossing,hr,he,sx,sy]
      have f : i ∉ supp (diff p) := fun h => e (sub h)
      simpa [supp,diff,hr,he,sub_eq_zero] using f
    refine ⟨p u,fun j hj => ?_⟩
    by_cases l : j.val<3
    · exact (adjacent j v l hv hj sv).trans (adjacent u v hu hv su sv).symm
    · exact (adjacent u j hu (by omega) su hj).symm
private lemma multiples (z : ℂ) (hz : IsPrimitiveRoot z 21) (m : Mask) (hm : good m)
    (a : E → ℚ) (rel : relation z a) (sub : supp a ⊆ cut m) :
    ∃ q : ℚ, ∀ i, a i=q*sign m i := by
  obtain ⟨p,rfl⟩ := (gradients z hz a).mp rel
  obtain ⟨A,f⟩ := fixedSide hm.1 p sub; obtain ⟨B,g⟩ := fixedSide hm.2 p sub
  refine ⟨B-A,fun i => ?_⟩; unfold sign diff
  cases u : side m (r i) <;> cases v : side m (c i) <;> simp [*]
private def bitsOf (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => bitsOf f k ||| (if f k then 2^k else 0)
private lemma getBit (f : ℕ → Bool) (n i : ℕ) :
    (bitsOf f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [bitsOf]
  | succ n ih =>
    simp only [bitsOf,Nat.testBit_or,ih]; by_cases h : i=n
    · subst i; cases f n <;> simp
    · have eq : (i < n+1) ↔ i < n := by omega
      cases f n <;> simp [Ne.symm h,eq]
private lemma bitBound (f : ℕ → Bool) (n : ℕ) : bitsOf f n < 2^n := by
  induction n with
  | zero => simp [bitsOf]
  | succ n ih =>
    rw [bitsOf]; apply Nat.or_lt_two_pow
    · rw [pow_succ]; omega
    · split <;> rw [pow_succ] <;> have := Nat.two_pow_pos n <;> omega
private def make (f : V → Bool) : Mask :=
  ⟨bitsOf (fun i => f (Fin.ofNat 10 (i+1))) 9,bitBound _ 9⟩
private lemma made (f : V → Bool) (h : f 0 = false) (j : V) : side (make f) j = f j := by
  by_cases z : j.val=0
  · have e : j=0 := Fin.ext z; subst j; simp [side,h]
  · have l : j.val-1<9 := by omega
    have e : Fin.ofNat 10 (j.val-1+1)=j := by apply Fin.ext; change _ % 10 = _; omega
    change ((j.val != 0) && (bitsOf _ 9).testBit (j.val-1)) = _
    rw [getBit,decide_eq_true l,e]; simp [bne_iff_ne,z]
private lemma smallerCut (z : ℂ) (hz : IsPrimitiveRoot z 21) (a : E → ℚ) (rel : relation z a)
    (ne : (supp a).Nonempty) : ∃ m : Mask, (cut m).Nonempty ∧ cut m ⊆ supp a := by
  obtain ⟨p,rfl⟩ := (gradients z hz a).mp rel
  obtain ⟨i,hi⟩ := ne
  let f (u : V) := decide (p u=p (r i))
  let g (u : V) := f u != f 0
  have gz : g 0=false := by simp [g]
  have diffi : p (r i)≠p (c i) := by simpa [supp,diff,sub_ne_zero] using hi
  refine ⟨make g,⟨i,?_⟩,?_⟩
  · simp only [cut,mem_filter,mem_univ,true_and,crossing,made g gz,g]
    have fr : f (r i)=true := by simp [f]
    have fc : f (c i)=false := by simp [f,diffi.symm]
    rw [fr,fc]; cases f 0 <;> decide
  · intro j hj; simp only [cut,mem_filter,mem_univ,true_and,crossing,made g gz,g] at hj
    simp only [supp,mem_filter,mem_univ,true_and,diff,sub_ne_zero]; intro eq
    have e : f (r j)=f (c j) := by simp [f,eq]
    simp [e] at hj
private def wdPart0 : Array ℕ := #[0,599186,1198372,1797558,16513,615443,1182117,1781047,
    33026,632208,1230886,1830068,
    49539,648465,1214631,1813557]
private def wdPart1 : Array ℕ := #[66052,534166,1264416,1732530,82565,550423,1248161,1716019,
    99078,567188,1296930,
    1765040,115591,583445,1280675,1748529]
private def wdPart2 : Array ℕ := #[132104,729242,1068332,1665470,148617,745499,1052077,
    1648959,165130,762264,1100846,
    1697980,181643,778521,1084591,1681469]
private def wdPart3 : Array ℕ := #[198156,664222,1134376,1600442,214669,680479,1118121,
    1583931,231182,697244,1166890,
    1632952,247695,713501,1150635,1616441]
private def wdPart4 : Array ℕ := #[264208,863362,1458484,2057638,280721,879619,1442229,
    2041127,297234,896384,1490998,
    2090148,313747,912641,1474743,2073637]
private def wdPart5 : Array ℕ := #[330260,798342,1524528,1992610,346773,814599,1508273,
    1976099,363286,831364,1557042,
    2025120,379799,847621,1540787,2008609]
private def wdPart6 : Array ℕ := #[396312,993418,1328444,1925550,412825,1009675,1312189,
    1909039,429338,1026440,1360958,
    1958060,445851,1042697,1344703,1941549]
private def wdPart7 : Array ℕ := #[462364,928398,1394488,1860522,478877,944655,1378233,
    1844011,495390,961420,1427002,
    1893032,511903,977677,1410747,1876521]
private def wdPart8 : Array ℕ := #[528416,79026,1726724,1277334,544929,95283,1710469,1260823,
    561442,112048,1759238,
    1309844,577955,128305,1742983,1293333]
private def wdPart9 : Array ℕ := #[594468,14006,1792768,1212306,610981,30263,1776513,1195795,
    627494,47028,1825282,
    1244816,644007,63285,1809027,1228305]
private def wdPart10 : Array ℕ := #[660520,209082,1596684,1145246,677033,225339,1580429,
    1128735,693546,242104,1629198,
    1177756,710059,258361,1612943,1161245]
private def wdPart11 : Array ℕ := #[726572,144062,1662728,1080218,743085,160319,1646473,
    1063707,759598,177084,1695242,
    1112728,776111,193341,1678987,1096217]
private def wdPart12 : Array ℕ := #[792624,343202,1986836,1537414,809137,359459,1970581,
    1520903,825650,376224,2019350,
    1569924,842163,392481,2003095,1553413]
private def wdPart13 : Array ℕ := #[858676,278182,2052880,1472386,875189,294439,2036625,
    1455875,891702,311204,2085394,
    1504896,908215,327461,2069139,1488385]
private def wdPart14 : Array ℕ := #[924728,473258,1856796,1405326,941241,489515,1840541,
    1388815,957754,506280,1889310,
    1437836,974267,522537,1873055,1421325]
private def wdPart15 : Array ℕ := #[990780,408238,1922840,1340298,1007293,424495,1906585,
    1323787,1023806,441260,1955354,
    1372808,1040319,457517,1939099,1356297]
private def wdPart16 : Array ℕ := #[1056832,1639634,158052,740854,1073345,1655891,141797,
    724343,1089858,1672656,190566,
    773364,1106371,1688913,174311,756853]
private def wdPart17 : Array ℕ := #[1122884,1574614,224096,675826,1139397,1590871,207841,
    659315,1155910,1607636,256610,
    708336,1172423,1623893,240355,691825]
private def wdPart18 : Array ℕ := #[1188936,1769690,28012,608766,1205449,1785947,11757,592255,
    1221962,1802712,60526,
    641276,1238475,1818969,44271,624765]
private def wdPart19 : Array ℕ := #[1254988,1704670,94056,543738,1271501,1720927,77801,527227,
    1288014,1737692,126570,
    576248,1304527,1753949,110315,559737]
private def wdPart20 : Array ℕ := #[1321040,1903810,418164,1000934,1337553,1920067,401909,
    984423,1354066,1936832,450678,
    1033444,1370579,1953089,434423,1016933]
private def wdPart21 : Array ℕ := #[1387092,1838790,484208,935906,1403605,1855047,467953,
    919395,1420118,1871812,516722,
    968416,1436631,1888069,500467,951905]
private def wdPart22 : Array ℕ := #[1453144,2033866,288124,868846,1469657,2050123,271869,
    852335,1486170,2066888,320638,
    901356,1502683,2083145,304383,884845]
private def wdPart23 : Array ℕ := #[1519196,1968846,354168,803818,1535709,1985103,337913,
    787307,1552222,2001868,386682,
    836328,1568735,2018125,370427,819817]
private def wdPart24 : Array ℕ := #[1585248,1119474,686404,220630,1601761,1135731,670149,
    204119,1618274,1152496,718918,
    253140,1634787,1168753,702663,236629]
private def wdPart25 : Array ℕ := #[1651300,1054454,752448,155602,1667813,1070711,736193,
    139091,1684326,1087476,784962,
    188112,1700839,1103733,768707,171601]
private def wdPart26 : Array ℕ := #[1717352,1249530,556364,88542,1733865,1265787,540109,72031,
    1750378,1282552,588878,
    121052,1766891,1298809,572623,104541]
private def wdPart27 : Array ℕ := #[1783404,1184510,622408,23514,1799917,1200767,606153,7003,
    1816430,1217532,654922,56024,
    1832943,1233789,638667,39513]
private def wdPart28 : Array ℕ := #[1849456,1383650,946516,480710,1865969,1399907,930261,
    464199,1882482,1416672,979030,
    513220,1898995,1432929,962775,496709]
private def wdPart29 : Array ℕ := #[1915508,1318630,1012560,415682,1932021,1334887,996305,
    399171,1948534,1351652,1045074,
    448192,1965047,1367909,1028819,431681]
private def wdPart30 : Array ℕ := #[1981560,1513706,816476,348622,1998073,1529963,800221,
    332111,2014586,1546728,848990,
    381132,2031099,1562985,832735,364621]
private def wdPart31 : Array ℕ := #[2047612,1448686,882520,283594,2064125,1464943,866265,
    267083,2080638,1481708,915034,
    316104,2097151,1497965,898779,299593]
private def wd (n : ℕ) : ℕ := ((#[wdPart0,wdPart1,wdPart2,wdPart3,wdPart4,wdPart5,wdPart6,
    wdPart7,wdPart8,wdPart9,
    wdPart10,wdPart11,wdPart12,wdPart13,wdPart14,wdPart15,wdPart16,wdPart17,wdPart18,
    wdPart19,wdPart20,wdPart21,wdPart22,wdPart23,wdPart24,wdPart25,wdPart26,wdPart27,
    wdPart28,wdPart29,wdPart30,wdPart31] : Array (Array ℕ))[n/16]!).getD (n%16) 0
private def lessPart0 : Array ℕ := #[0,0,0,1,0,0,0,0,0,0,0,0,4,0,0,0]
private def lessPart1 : Array ℕ := #[0,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart2 : Array ℕ := #[0,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart3 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart4 : Array ℕ := #[0,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart5 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart6 : Array ℕ := #[32,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart7 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart8 : Array ℕ := #[0,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart9 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart10 : Array ℕ := #[32,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart11 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart12 : Array ℕ := #[64,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart13 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart14 : Array ℕ := #[32,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart15 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart16 : Array ℕ := #[0,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart17 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart18 : Array ℕ := #[32,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart19 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart20 : Array ℕ := #[64,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart21 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart22 : Array ℕ := #[32,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart23 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart24 : Array ℕ := #[128,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart25 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart26 : Array ℕ := #[32,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart27 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart28 : Array ℕ := #[64,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart29 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart30 : Array ℕ := #[32,0,0,0,4,0,0,0,8,0,0,0,4,0,0,0]
private def lessPart31 : Array ℕ := #[16,0,0,0,4,0,0,0,8,0,0,0,1,2,1,0]
private def less (n : ℕ) : ℕ := ((#[lessPart0,lessPart1,lessPart2,lessPart3,lessPart4,
    lessPart5,lessPart6,lessPart7,
    lessPart8,lessPart9,lessPart10,lessPart11,lessPart12,lessPart13,lessPart14,lessPart15,
    lessPart16,lessPart17,lessPart18,lessPart19,lessPart20,lessPart21,lessPart22,
    lessPart23,lessPart24,lessPart25,lessPart26,lessPart27,lessPart28,lessPart29,
    lessPart30,lessPart31] : Array (Array ℕ))[n/16]!).getD (n%16) 0
private def clsPart0 : Array ℕ := #[0,19,19,0,0,18,18,14,0,18,18,14,0,7,7,12,0,18,18,14,0,1,1,
    6,0,7,7,12,0,8,8,15]
private def clsPart1 : Array ℕ := #[0,18,18,14,0,17,17,13,0,1,1,6,0,16,16,4,0,7,7,12,0,2,2,10,
    0,8,8,15,0,15,15,8]
private def clsPart2 : Array ℕ := #[0,18,18,14,0,17,17,13,0,17,17,13,0,9,9,11,0,1,1,6,0,3,3,5,
    0,16,16,4,0,10,10,2]
private def clsPart3 : Array ℕ := #[0,7,7,12,0,9,9,11,0,2,2,10,0,11,11,9,0,8,8,15,0,4,4,16,0,
    15,15,8,0,12,12,7]
private def clsPart4 : Array ℕ := #[0,18,18,14,0,1,1,6,0,17,17,13,0,2,2,10,0,17,17,13,0,3,3,5,
    0,9,9,11,0,4,4,16]
private def clsPart5 : Array ℕ := #[0,1,1,6,0,3,3,5,0,3,3,5,0,5,5,3,0,16,16,4,0,5,5,3,0,10,10,
    2,0,6,6,1]
private def clsPart6 : Array ℕ := #[0,7,7,12,0,16,16,4,0,9,9,11,0,11,11,9,0,2,2,10,0,5,5,3,0,
    11,11,9,0,13,13,17]
private def clsPart7 : Array ℕ := #[0,8,8,15,0,10,10,2,0,4,4,16,0,13,13,17,0,15,15,8,0,6,6,1,
    0,12,12,7,0,14,14,18]
private def clsPart8 : Array ℕ := #[0,18,18,14,0,7,7,12,0,1,1,6,0,8,8,15,0,17,17,13,0,16,16,4,
    0,2,2,10,0,15,15,8]
private def clsPart9 : Array ℕ := #[0,17,17,13,0,9,9,11,0,3,3,5,0,10,10,2,0,9,9,11,0,11,11,9,
    0,4,4,16,0,12,12,7]
private def clsPart10 : Array ℕ := #[0,1,1,6,0,2,2,10,0,3,3,5,0,4,4,16,0,3,3,5,0,5,5,3,0,5,5,
    3,0,6,6,1]
private def clsPart11 : Array ℕ := #[0,16,16,4,0,11,11,9,0,5,5,3,0,13,13,17,0,10,10,2,0,13,13,
    17,0,6,6,1,0,14,14,18]
private def clsPart12 : Array ℕ := #[0,7,7,12,0,8,8,15,0,16,16,4,0,15,15,8,0,9,9,11,0,10,10,2,
    0,11,11,9,0,12,12,7]
private def clsPart13 : Array ℕ := #[0,2,2,10,0,4,4,16,0,5,5,3,0,6,6,1,0,11,11,9,0,13,13,17,0,
    13,13,17,0,14,14,18]
private def clsPart14 : Array ℕ := #[0,8,8,15,0,15,15,8,0,10,10,2,0,12,12,7,0,4,4,16,0,6,6,1,
    0,13,13,17,0,14,14,18]
private def clsPart15 : Array ℕ := #[0,15,15,8,0,12,12,7,0,6,6,1,0,14,14,18,0,12,12,7,0,14,14,
    18,0,14,14,18,0,0,0,19]
private def cls (n : ℕ) : ℕ := ((#[clsPart0,clsPart1,clsPart2,clsPart3,clsPart4,clsPart5,
    clsPart6,clsPart7,clsPart8,
    clsPart9,clsPart10,clsPart11,clsPart12,clsPart13,clsPart14,clsPart15] : Array
      (Array ℕ))[n/32]!).getD (n%32) 0
private def weightNPart0 : Array ℕ := #[0,7,7,14,3,8,8,13,3,8,8,13,6,9,9,12,3,8,8,13,6,9,9,12,
    6,9,9,12,9,10,10,11]
private def weightNPart1 : Array ℕ := #[3,8,8,13,6,9,9,12,6,9,9,12,9,10,10,11,6,9,9,12,9,10,
    10,11,9,10,10,11,12,11,11,10]
private def weightNPart2 : Array ℕ := #[3,8,8,13,6,9,9,12,6,9,9,12,9,10,10,11,6,9,9,12,9,10,
    10,11,9,10,10,11,12,11,11,10]
private def weightNPart3 : Array ℕ := #[6,9,9,12,9,10,10,11,9,10,10,11,12,11,11,10,9,10,10,11,
    12,11,11,10,12,11,11,10,15,12,
    12,9]
private def weightNPart4 : Array ℕ := #[3,8,8,13,6,9,9,12,6,9,9,12,9,10,10,11,6,9,9,12,9,10,
    10,11,9,10,10,11,12,11,11,10]
private def weightNPart5 : Array ℕ := #[6,9,9,12,9,10,10,11,9,10,10,11,12,11,11,10,9,10,10,11,
    12,11,11,10,12,11,11,10,15,12,
    12,9]
private def weightNPart6 : Array ℕ := #[6,9,9,12,9,10,10,11,9,10,10,11,12,11,11,10,9,10,10,11,
    12,11,11,10,12,11,11,10,15,12,
    12,9]
private def weightNPart7 : Array ℕ := #[9,10,10,11,12,11,11,10,12,11,11,10,15,12,12,9,12,11,
    11,10,15,12,12,9,15,12,12,9,18,13,
    13,8]
private def weightNPart8 : Array ℕ := #[3,8,8,13,6,9,9,12,6,9,9,12,9,10,10,11,6,9,9,12,9,10,
    10,11,9,10,10,11,12,11,11,10]
private def weightNPart9 : Array ℕ := #[6,9,9,12,9,10,10,11,9,10,10,11,12,11,11,10,9,10,10,11,
    12,11,11,10,12,11,11,10,15,12,
    12,9]
private def weightNPart10 : Array ℕ := #[6,9,9,12,9,10,10,11,9,10,10,11,12,11,11,10,9,10,10,
    11,12,11,11,10,12,11,11,10,15,12,
    12,9]
private def weightNPart11 : Array ℕ := #[9,10,10,11,12,11,11,10,12,11,11,10,15,12,12,9,12,11,
    11,10,15,12,12,9,15,12,12,9,18,13,
    13,8]
private def weightNPart12 : Array ℕ := #[6,9,9,12,9,10,10,11,9,10,10,11,12,11,11,10,9,10,10,
    11,12,11,11,10,12,11,11,10,15,12,
    12,9]
private def weightNPart13 : Array ℕ := #[9,10,10,11,12,11,11,10,12,11,11,10,15,12,12,9,12,11,
    11,10,15,12,12,9,15,12,12,9,18,13,
    13,8]
private def weightNPart14 : Array ℕ := #[9,10,10,11,12,11,11,10,12,11,11,10,15,12,12,9,12,11,
    11,10,15,12,12,9,15,12,12,9,18,13,
    13,8]
private def weightNPart15 : Array ℕ := #[12,11,11,10,15,12,12,9,15,12,12,9,18,13,13,8,15,12,
    12,9,18,13,13,8,18,13,13,8,21,14,
    14,7]
private def weightN (n : ℕ) : ℕ := ((#[weightNPart0,weightNPart1,weightNPart2,weightNPart3,
    weightNPart4,weightNPart5,
    weightNPart6,weightNPart7,weightNPart8,weightNPart9,weightNPart10,weightNPart11,
    weightNPart12,weightNPart13,weightNPart14,weightNPart15] : Array (Array ℕ))[n/32]!).getD
      (n%32) 0
private def approvedPart0 : Array ℕ := #[0,1,1,0,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart1 : Array ℕ := #[1,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart2 : Array ℕ := #[1,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart3 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart4 : Array ℕ := #[1,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart5 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart6 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart7 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart8 : Array ℕ := #[1,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart9 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart10 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart11 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart12 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart13 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart14 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,1,1,1]
private def approvedPart15 : Array ℕ := #[0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,
    1,1,0,0,0,1]
private def approved (n : ℕ) : ℕ := ((#[approvedPart0,approvedPart1,approvedPart2,
    approvedPart3,approvedPart4,approvedPart5,
    approvedPart6,approvedPart7,approvedPart8,approvedPart9,approvedPart10,approvedPart11,
    approvedPart12,approvedPart13,approvedPart14,approvedPart15] : Array
      (Array ℕ))[n/32]!).getD (n%32) 0
private def w (m : Mask) := wd m.val
private def yes (m : Mask) := approved m.val == 1
private def witness (m : Mask) : Mask := Fin.ofNat 512 (less m.val)
public abbrev O := Fin 20
public def first : O → Mask := ![4, 133, 141, 149, 157, 181, 189, 262, 270, 294, 302, 310,
    318, 366, 382, 391, 423, 439, 447, 511]
private def family (m : Mask) : O := Fin.ofNat 20 (cls m.val)
private def inside (u v : ℕ) := u &&& v == u
private def adj (m : Mask) := ∀ i : E, (w m).testBit i.val = crossing m i
private instance decAdj (m : Mask) : Decidable (adj m) := by unfold adj; infer_instance
private instance decCon (m : Mask) (t : Bool) : Decidable (connected m t) := by
  unfold connected; infer_instance
private instance decGood (m : Mask) : Decidable (good m) := by unfold good; infer_instance
private def properties (n : ℕ) := let m := Fin.ofNat 512 n
  adj m ∧ w m<2^21 ∧ (good m ↔ yes m) ∧ (cut m).card=weightN m.val ∧
  (yes m → w m≠0) ∧ (¬yes m → w m≠0 → w (witness m)≠0 ∧
    inside (w (witness m)) (w m) ∧ w (witness m)≠w m)
private instance dProp (n : ℕ) : Decidable (properties n) := by unfold properties; infer_instance
private lemma propAllAt0 : ∀ u : Fin 16, properties (0 + u.val) := by decide +kernel
private lemma propAllAt16 : ∀ u : Fin 16, properties (16 + u.val) := by decide +kernel
private lemma propAllAt32 : ∀ u : Fin 16, properties (32 + u.val) := by decide +kernel
private lemma propAllAt48 : ∀ u : Fin 16, properties (48 + u.val) := by decide +kernel
private lemma propAllAt64 : ∀ u : Fin 16, properties (64 + u.val) := by decide +kernel
private lemma propAllAt80 : ∀ u : Fin 16, properties (80 + u.val) := by decide +kernel
private lemma propAllAt96 : ∀ u : Fin 16, properties (96 + u.val) := by decide +kernel
private lemma propAllAt112 : ∀ u : Fin 16, properties (112 + u.val) := by decide +kernel
private lemma propAllAt128 : ∀ u : Fin 16, properties (128 + u.val) := by decide +kernel
private lemma propAllAt144 : ∀ u : Fin 16, properties (144 + u.val) := by decide +kernel
private lemma propAllAt160 : ∀ u : Fin 16, properties (160 + u.val) := by decide +kernel
private lemma propAllAt176 : ∀ u : Fin 16, properties (176 + u.val) := by decide +kernel
private lemma propAllAt192 : ∀ u : Fin 16, properties (192 + u.val) := by decide +kernel
private lemma propAllAt208 : ∀ u : Fin 16, properties (208 + u.val) := by decide +kernel
private lemma propAllAt224 : ∀ u : Fin 16, properties (224 + u.val) := by decide +kernel
private lemma propAllAt240 : ∀ u : Fin 16, properties (240 + u.val) := by decide +kernel
private lemma propAllAt256 : ∀ u : Fin 16, properties (256 + u.val) := by decide +kernel
private lemma propAllAt272 : ∀ u : Fin 16, properties (272 + u.val) := by decide +kernel
private lemma propAllAt288 : ∀ u : Fin 16, properties (288 + u.val) := by decide +kernel
private lemma propAllAt304 : ∀ u : Fin 16, properties (304 + u.val) := by decide +kernel
private lemma propAllAt320 : ∀ u : Fin 16, properties (320 + u.val) := by decide +kernel
private lemma propAllAt336 : ∀ u : Fin 16, properties (336 + u.val) := by decide +kernel
private lemma propAllAt352 : ∀ u : Fin 16, properties (352 + u.val) := by decide +kernel
private lemma propAllAt368 : ∀ u : Fin 16, properties (368 + u.val) := by decide +kernel
private lemma propAllAt384 : ∀ u : Fin 16, properties (384 + u.val) := by decide +kernel
private lemma propAllAt400 : ∀ u : Fin 16, properties (400 + u.val) := by decide +kernel
private lemma propAllAt416 : ∀ u : Fin 16, properties (416 + u.val) := by decide +kernel
private lemma propAllAt432 : ∀ u : Fin 16, properties (432 + u.val) := by decide +kernel
private lemma propAllAt448 : ∀ u : Fin 16, properties (448 + u.val) := by decide +kernel
private lemma propAllAt464 : ∀ u : Fin 16, properties (464 + u.val) := by decide +kernel
private lemma propAllAt480 : ∀ u : Fin 16, properties (480 + u.val) := by decide +kernel
private lemma propAllAt496 : ∀ u : Fin 16, properties (496 + u.val) := by decide +kernel
private lemma propAllFrom0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 192) : properties n := by
  by_cases h0 : n < 16
  · exact (show 0 + (n-0) = n by omega) ▸ propAllAt0 ⟨n - 0, by omega⟩
  by_cases h16 : n < 32
  · exact (show 16 + (n-16) = n by omega) ▸ propAllAt16 ⟨n - 16, by omega⟩
  by_cases h32 : n < 48
  · exact (show 32 + (n-32) = n by omega) ▸ propAllAt32 ⟨n - 32, by omega⟩
  by_cases h48 : n < 64
  · exact (show 48 + (n-48) = n by omega) ▸ propAllAt48 ⟨n - 48, by omega⟩
  by_cases h64 : n < 80
  · exact (show 64 + (n-64) = n by omega) ▸ propAllAt64 ⟨n - 64, by omega⟩
  by_cases h80 : n < 96
  · exact (show 80 + (n-80) = n by omega) ▸ propAllAt80 ⟨n - 80, by omega⟩
  by_cases h96 : n < 112
  · exact (show 96 + (n-96) = n by omega) ▸ propAllAt96 ⟨n - 96, by omega⟩
  by_cases h112 : n < 128
  · exact (show 112 + (n-112) = n by omega) ▸ propAllAt112 ⟨n - 112, by omega⟩
  by_cases h128 : n < 144
  · exact (show 128 + (n-128) = n by omega) ▸ propAllAt128 ⟨n - 128, by omega⟩
  by_cases h144 : n < 160
  · exact (show 144 + (n-144) = n by omega) ▸ propAllAt144 ⟨n - 144, by omega⟩
  by_cases h160 : n < 176
  · exact (show 160 + (n-160) = n by omega) ▸ propAllAt160 ⟨n - 160, by omega⟩
  exact (show 176 + (n-176) = n by omega) ▸ propAllAt176 ⟨n - 176, by omega⟩
private lemma propAllFrom192 (n : ℕ) (lo : 192 ≤ n) (hi : n < 384) : properties n := by
  by_cases h192 : n < 208
  · exact (show 192 + (n-192) = n by omega) ▸ propAllAt192 ⟨n - 192, by omega⟩
  by_cases h208 : n < 224
  · exact (show 208 + (n-208) = n by omega) ▸ propAllAt208 ⟨n - 208, by omega⟩
  by_cases h224 : n < 240
  · exact (show 224 + (n-224) = n by omega) ▸ propAllAt224 ⟨n - 224, by omega⟩
  by_cases h240 : n < 256
  · exact (show 240 + (n-240) = n by omega) ▸ propAllAt240 ⟨n - 240, by omega⟩
  by_cases h256 : n < 272
  · exact (show 256 + (n-256) = n by omega) ▸ propAllAt256 ⟨n - 256, by omega⟩
  by_cases h272 : n < 288
  · exact (show 272 + (n-272) = n by omega) ▸ propAllAt272 ⟨n - 272, by omega⟩
  by_cases h288 : n < 304
  · exact (show 288 + (n-288) = n by omega) ▸ propAllAt288 ⟨n - 288, by omega⟩
  by_cases h304 : n < 320
  · exact (show 304 + (n-304) = n by omega) ▸ propAllAt304 ⟨n - 304, by omega⟩
  by_cases h320 : n < 336
  · exact (show 320 + (n-320) = n by omega) ▸ propAllAt320 ⟨n - 320, by omega⟩
  by_cases h336 : n < 352
  · exact (show 336 + (n-336) = n by omega) ▸ propAllAt336 ⟨n - 336, by omega⟩
  by_cases h352 : n < 368
  · exact (show 352 + (n-352) = n by omega) ▸ propAllAt352 ⟨n - 352, by omega⟩
  exact (show 368 + (n-368) = n by omega) ▸ propAllAt368 ⟨n - 368, by omega⟩
private lemma propAllFrom384 (n : ℕ) (lo : 384 ≤ n) (hi : n < 512) : properties n := by
  by_cases h384 : n < 400
  · exact (show 384 + (n-384) = n by omega) ▸ propAllAt384 ⟨n - 384, by omega⟩
  by_cases h400 : n < 416
  · exact (show 400 + (n-400) = n by omega) ▸ propAllAt400 ⟨n - 400, by omega⟩
  by_cases h416 : n < 432
  · exact (show 416 + (n-416) = n by omega) ▸ propAllAt416 ⟨n - 416, by omega⟩
  by_cases h432 : n < 448
  · exact (show 432 + (n-432) = n by omega) ▸ propAllAt432 ⟨n - 432, by omega⟩
  by_cases h448 : n < 464
  · exact (show 448 + (n-448) = n by omega) ▸ propAllAt448 ⟨n - 448, by omega⟩
  by_cases h464 : n < 480
  · exact (show 464 + (n-464) = n by omega) ▸ propAllAt464 ⟨n - 464, by omega⟩
  by_cases h480 : n < 496
  · exact (show 480 + (n-480) = n by omega) ▸ propAllAt480 ⟨n - 480, by omega⟩
  exact (show 496 + (n-496) = n by omega) ▸ propAllAt496 ⟨n - 496, by omega⟩
private lemma propAll (n : ℕ) (lo : 0 ≤ n) (hi : n < 512) : properties n := by
  by_cases h0 : n < 192
  · exact propAllFrom0 n (by omega) (by omega)
  by_cases h192 : n < 384
  · exact propAllFrom192 n (by omega) (by omega)
  exact propAllFrom384 n (by omega) (by omega)
private lemma spec (m : Mask) : adj m ∧ w m<2^21 ∧ (good m ↔ yes m) ∧
    (cut m).card=weightN m.val ∧ (yes m → w m≠0) ∧ (¬yes m → w m≠0 →
      w (witness m)≠0 ∧ inside (w (witness m)) (w m) ∧ w (witness m)≠w m) := by
  simpa [properties] using propAll m.val (by omega) m.isLt
private lemma cutBit (m : Mask) (i : E) : i∈cut m ↔ (w m).testBit i.val := by
  simp [cut,(spec m).1 i]
private lemma cutEq (m n : Mask) : cut m=cut n ↔ w m=w n := by
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro k; by_cases hi : k<21
    · let i : E := ⟨k,hi⟩; exact Bool.eq_iff_iff.mpr ((cutBit m i).symm.trans (h ▸ cutBit n i))
    · have hn : 21 ≤ k := by omega
      rw [Nat.testBit_lt_two_pow ((spec m).2.1.trans_le (Nat.pow_le_pow_right (by decide) hn)),
        Nat.testBit_lt_two_pow ((spec n).2.1.trans_le (Nat.pow_le_pow_right (by decide) hn))]
  · intro eq; ext i; rw [cutBit,cutBit,eq]
private lemma cutNonempty (m : Mask) : (cut m).Nonempty ↔ w m≠0 := by
  constructor
  · rintro ⟨i,hi⟩ z; have h := (cutBit m i).mp hi; simp [z] at h
  · intro nz; by_contra empty; have eq : cut m=cut 0 := by
      rw [not_nonempty_iff_eq_empty.mp empty]; symm; decide +kernel
    exact nz ((cutEq ..).mp eq |>.trans (by decide : w 0=0))
private lemma cutSubset {m n : Mask} (h : inside (w m) (w n)) : cut m ⊆ cut n := by
  have eq := beq_iff_eq.mp h
  intro i hi; rw [cutBit] at hi ⊢
  have q := congrArg (fun k : ℕ => k.testBit i.val) eq
  simpa [hi] using q
private lemma characterized (z : ℂ) (hz : IsPrimitiveRoot z 21) (S : Finset E) :
    primitive z S ↔ ∃ m : Mask, good m ∧ cut m=S := by
  constructor
  · rintro ⟨ne,⟨a,rel,rfl⟩,minimal⟩
    obtain ⟨m,mne,mt⟩ := smallerCut z hz a rel ne
    have validRel (m : Mask) : relation z (sign m) := (gradients z hz _).mpr ⟨_,rfl⟩
    have eq : cut m = supp a := by rw [←signMem] at mne mt ⊢; exact minimal _ (validRel m) mne mt
    refine ⟨m,?_,eq⟩; by_contra bad
    obtain ⟨u,hlt,neq⟩ := (spec m).2.2.2.2.2 (fun y => bad ((spec m).2.2.1.mpr y))
      ((cutNonempty ..).mp mne)
    have q := minimal (sign (witness m)) (validRel _) (signMem _ ▸ (cutNonempty _).mpr u)
      (by rw [signMem,←eq]; exact cutSubset hlt)
    rw [signMem,←eq] at q; exact neq ((cutEq ..).mp q)
  · rintro ⟨m,h,rfl⟩
    refine ⟨(cutNonempty _).mpr ((spec m).2.2.2.2.1 ((spec m).2.2.1.mp h)),
      ⟨sign m,(gradients z hz _).mpr ⟨_,rfl⟩,signMem _⟩,?_⟩
    intro a rel ne sub; obtain ⟨q,hq⟩ := multiples z hz m h a rel sub
    have nz : q≠0 := by intro eq; obtain ⟨i,hi⟩ := ne; simp [supp,hq,eq] at hi
    rw [←signMem]; ext i; simp [supp,hq,nz]
private lemma cutInj : Function.Injective cut := by
  intro m n e; have same (i : E) : crossing m i=crossing n i := by
    rw [←(spec m).1,←(spec n).1,(cutEq ..).mp e]
  have col (v : V) (hv : 3 ≤ v.val) : side m v=side n v := by
    obtain ⟨i,hr,hc⟩ := incident 0 v (by decide) hv
    simpa [crossing,hr,hc,side] using same i
  have all (v : V) : side m v=side n v := by
    by_cases l : 3 ≤ v.val; · exact col v l
    obtain ⟨i,hr,hc⟩ := incident v 3 (by omega) (by decide)
    have t := same i; simp only [crossing,hr,hc,col 3 (by decide)] at t
    simpa using t
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
  by_cases h : j < 9
  · let v : V := ⟨j+1,by omega⟩; simpa [v,side] using all v
  · have lim : 512 ≤ 2^j := (show 2^9 ≤ 2^j from Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow (m.isLt.trans_le lim),Nat.testBit_lt_two_pow (n.isLt.trans_le lim)]
public def rotates (S T : Finset E) (t : E) := ∀ i : E, i∈S ↔ i+t∈T
public def similar (S T : Finset E) := ∃ t, rotates S T t
private lemma comp {A B C : Finset E} {t u : E} (h : rotates A B t) (g : rotates B C u) :
    rotates A C (t+u) := fun i => by simpa [add_assoc] using (h i).trans (g (i+t))
private lemma unrotate {A B : Finset E} {t : E} (h : rotates A B t) : rotates B A (-t) := by
  intro i; simpa [sub_eq_add_neg,add_assoc] using (h (i+(-t))).symm
private def rotated (w : ℕ) (t : E) := ((w <<< t.val) ||| (w >>> (21-t.val))) % 2^21
private lemma rotBit (w : ℕ) (lim : w < 2 ^ 21) (i t : E) : (rotated w t).testBit (i + t).val =
    w.testBit i.val := by
  simp only [rotated,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,
    decide_eq_true (i+t).isLt,Bool.true_and]
  by_cases h : i.val+t.val<21
  · have eq : (i+t).val=i.val+t.val := Nat.mod_eq_of_lt h
    rw [eq,show i.val+t.val-t.val=i.val by omega,show 21-t.val+(i.val+t.val)=21+i.val by omega]
    have L : w < 2^(21+i.val) := lim.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow L]
  · have eq : (i+t).val=i.val+t.val-21 := by change (i.val+t.val)%21=_; omega
    simp [eq,show ¬t.val ≤ i.val+t.val-21 by omega,show 21-t.val+(i.val+t.val-21)=i.val by omega]
private lemma rotationTest (m n : Mask) (t : E) : rotates (cut m) (cut n) t ↔ rotated
    (w m) t=w n := by
  constructor
  · intro e; apply Nat.eq_of_testBit_eq; intro i; by_cases sm : i<21
    · let y : E := ⟨i,sm⟩; let x := y-t; have xt : x+t=y := sub_add_cancel ..
      change (rotated (w m) t).testBit y.val = (w n).testBit y.val
      rw [←xt,rotBit _ (spec m).2.1]; apply Bool.eq_iff_iff.mpr
      exact (cutBit m x).symm.trans ((e x).trans (cutBit n _))
    · have bd := Nat.pow_le_pow_right (by decide : 0<2) (show 21 ≤ i by omega)
      have L : rotated (w m) t < 2^21 := Nat.mod_lt _ (by decide)
      rw [Nat.testBit_lt_two_pow (L.trans_le bd),Nat.testBit_lt_two_pow ((spec n).2.1.trans_le bd)]
  · intro eq i; rw [cutBit,cutBit,←eq,rotBit _ (spec m).2.1]
private def offsets (m : Mask) : E := Fin.ofNat 21 ((#[0,1,2,0,0,10,17,16,1,4,11,10,0,8,15,10,
    2,19,5,4,0,9,16,17,0,2,9,4,0,8,15,9,3,13,20,19,
    0,13,20,19,0,3,10,11,0,13,20,11,0,17,3,19,0,9,16,19,0,2,9,3,0,13,20,19,4,7,14,13,0,10,
    17,16,0,7,14,13,0,8,15,10,0,18,4,5,0,9,16,17,0,7,14,5,0,8,15,5,0,11,18,13,0,11,18,13,
    0,3,10,13,0,8,15,13,0,17,3,18,0,9,16,18,0,7,14,13,0,8,15,13,5,1,8,7,0,0,7,8,0,4,11,10,
    0,0,7,10,0,1,8,7,0,0,7,8,0,2,9,4,0,0,7,9,0,12,19,20,0,12,19,20,0,3,10,11,0,12,19,11,0,
    1,8,20,0,0,7,20,0,2,9,20,0,0,7,20,0,5,12,7,0,10,17,8,0,5,12,7,0,5,12,10,0,18,4,7,0,9,
    16,8,0,2,9,7,0,8,15,9,0,11,18,12,0,11,18,8,0,3,10,12,0,11,18,12,0,1,8,7,0,9,16,8,0,2,
    9,7,0,8,15,9,6,16,2,1,0,14,0,16,0,15,1,2,0,14,0,15,0,19,5,4,0,19,5,17,0,15,1,4,0,19,5,
    4,0,16,2,1,0,14,0,16,0,15,1,2,0,14,0,11,0,17,3,19,0,14,0,19,0,15,1,3,0,14,0,19,0,6,13,
    14,0,6,13,16,0,6,13,14,0,6,13,15,0,18,4,5,0,18,4,17,0,6,13,5,0,6,13,5,0,16,2,14,0,11,
    18,16,0,15,1,14,0,14,0,15,0,17,3,14,0,17,3,18,0,15,1,14,0,14,0,15,0,20,6,1,0,20,6,0,0,
    4,11,2,0,4,11,10,0,20,6,1,0,20,6,17,0,20,6,4,0,20,6,4,0,12,19,1,0,12,19,0,0,3,10,2,0,
    12,19,11,0,17,3,1,0,20,6,0,0,2,9,3,0,20,6,0,0,5,12,6,0,10,17,16,0,5,12,2,0,5,12,10,0,
    18,4,6,0,18,4,17,0,5,12,6,0,5,12,6,0,16,2,1,0,11,18,16,0,3,10,2,0,11,18,12,0,17,3,1,0,
    17,3,18,0,2,9,3,0,0,0,0] : Array ℕ).getD m.val 0)
private lemma ofClass (m : Mask) (h : good m) : similar (cut (first (family m))) (cut m) := by
  refine ⟨offsets m,(rotationTest ..).mpr ?_⟩
  exact (by decide +kernel : ∀ k : Mask, yes k=true → rotated (w (first (family k)))
    (offsets k)=w k) m ((spec m).2.2.1.mp h)
private lemma separate (i j : O) : similar (cut (first i)) (cut (first j)) ↔ i=j := by
  constructor
  · rintro ⟨t,h⟩
    exact (by decide +kernel : ∀ i j : O, ∀ t : E, rotated (w (first i)) t=w (first j) →
      i=j) i j t ((rotationTest ..).mp h)
  · rintro rfl; exact ⟨0,fun x => by simp⟩
public def allCuts := (univ.filter (fun m => yes m=true)).image cut
public def reps := univ.image (fun j : O => cut (first j))
private lemma member (z : ℂ) (h : IsPrimitiveRoot z 21) (S : Finset E) : S∈allCuts ↔
    primitive z S := by
  rw [characterized _ h]; simp [allCuts, fun m => (spec m).2.2.1]
private lemma counts (k : ℕ) : (allCuts.filter (·.card=k)).card =
    (univ.filter (fun m : Mask => yes m && decide (weightN m.val=k))).card := by
  rw [allCuts,Finset.filter_image]; rw [card_image_of_injective _ cutInj]
  simp [Finset.filter_filter, fun m => (spec m).2.2.2.1]
private lemma firstInj : Function.Injective (fun j : O => cut (first j)) := by
  intro i j eq; exact (separate ..).mp ⟨0, fun x => by simp [eq]⟩
private lemma repCount (k : ℕ) : (reps.filter (·.card=k)).card =
    (univ.filter (fun o : O => weightN (first o).val=k)).card := by
  rw [reps,Finset.filter_image,card_image_of_injective _ firstInj]; simp [fun m => (spec m).2.2.2.1]
public def sizes : Fin 8 → ℕ := ![3,7,8,9,10,11,12,13]
public def perSize : Fin 8 → ℕ := ![7,3,21,63,105,105,63,21]
public def perOrbit : Fin 8 → ℕ := ![1,1,1,3,5,5,3,1]
private lemma sign3 (m : Mask) (i : E) : sign m i=0 ∨ sign m i=1 ∨ sign m i= -1 := by
  unfold sign diff
  cases h : side m (r i) <;> cases g : side m (c i) <;> norm_num [h,g]
private lemma oriented (z : ℂ) (hz : IsPrimitiveRoot z 21) (m : Mask) (hm : good m)
    (a : E → ℤ) (h : relation z (fun i => (a i : ℚ)))
    (same : supp (fun i => (a i : ℚ)) = cut m)
    (primitiveGcd : ∀ d : ℕ, (∀ i, d ∣ (a i).natAbs) → d ≤ 1) :
    (∀ i, (a i : ℚ)=sign m i) ∨ (∀ i, (a i : ℚ)= -sign m i) := by
  obtain ⟨q,H⟩ := multiples z hz m hm _ h same.le
  obtain ⟨j,hj⟩ := (cutNonempty m).mpr ((spec m).2.2.2.2.1 ((spec m).2.2.1.mp hm))
  have non : sign m j ≠ 0 := by rw [←signMem] at hj; simpa [supp] using hj
  have w : q = (a j : ℚ) ∨ q = -(a j : ℚ) := by
    have t := H j
    rcases sign3 m j with h|h|h
    · exact (non h).elim
    · left; simpa [h] using t.symm
    · right; rw [h,mul_neg_one] at t; linarith
  have bound := primitiveGcd (a j).natAbs (fun i => by
    have t := H i; rcases w with w|w <;> rcases sign3 m i with e|e|e <;> rw [w,e] at t
    all_goals norm_num at t
    all_goals norm_cast at t
    all_goals simp [t])
  have unit : a j=1 ∨ a j= -1 := by
    have nz : a j ≠ 0 := by rw [←same] at hj; simpa [supp] using hj
    omega
  have e : q=1 ∨ q= -1 := by rcases unit with u|u <;> rw [u] at w <;> norm_num at w <;> tauto
  rcases e with e|e
  · exact Or.inl (fun i => by simpa [e] using H i)
  · exact Or.inr (fun i => by simpa [e] using H i)
end LenstraRoots
open LenstraRoots Finset

/-- **Primitive rational relations among the twenty-first roots of unity.**
Let $z$ be a primitive twenty-first root of unity, and regard $z^i$ ($0 \le i < 21$) as the
edge of $K_{3,7}$ joining vertex $i \bmod 3$ of the part of size $3$ to vertex $i \bmod 7$ of
the part of size $7$. The sets $S$ of exponents for which $\{z^i : i \in S\}$ is linearly
dependent over $\mathbb{Q}$ while no proper nonempty subset is are exactly the edge sets of the
cuts of $K_{3,7}$ whose two sides both induce connected subgraphs. For such a cut, with sides
$X$ and $Y$, the vector that is $1$ at $i$ when $i \bmod 3 \in X$ and $i \bmod 7 \in Y$, $-1$
when $i \bmod 3 \in Y$ and $i \bmod 7 \in X$, and $0$ elsewhere is a rational relation among
the $z^i$ with support exactly the cut. Every rational relation supported in the cut is a
rational multiple of it, and every integer relation with support the cut whose coefficients
have no common divisor greater than $1$ is it or its negative. There are $388$ such sets:
$7, 3, 21, 63, 105, 105, 63, 21$ of sizes $3, 7, 8, 9, 10, 11, 12, 13$. Shifting exponents by
$t$ modulo $21$ multiplies each $z^i$ by $z^t$. There are $20$ fixed representatives among these
sets, $1, 1, 1, 3, 5, 5, 3, 1$ of those sizes, no two related by a shift, and every one of the
$388$ sets is a shift of exactly one of them; so the shifts split the sets into $20$ classes.

Source: H. W. Lenstra, Jr., *Vanishing sums of roots of unity*, Math. Centre Tracts 100/101 (1979),
[§2, pp. 256–257](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1979d/art.pdf#page=9).
Lenstra defines primitive relations and their similarity. The cut classification and all
counts for conductor $21$ are derived here. -/
public theorem primitive_rational_relations_among_the_twenty_first_roots_of_unity :
    ∀ z : ℂ, IsPrimitiveRoot z 21 →
      (∀ S : Finset E, primitive z S ↔ ∃ m : Mask, good m ∧ cut m=S) ∧
      (∀ m : Mask, good m → relation z (sign m) ∧ supp (sign m)=cut m ∧
        ∀ a : E → ℚ, relation z a → supp a ⊆ cut m → ∃ q : ℚ, ∀ i, a i=q*sign m i) ∧
      (∀ S : Finset E, S∈allCuts ↔ primitive z S) ∧ allCuts.card=388 ∧ reps.card=20 ∧
      (∀ S ∈ allCuts, ∃! j : O, similar (cut (first j)) S) ∧
      (∀ j : O, primitive z (cut (first j))) ∧
      (∀ k : Fin 8, (allCuts.filter (·.card=sizes k)).card=perSize k ∧
        (reps.filter (·.card=sizes k)).card=perOrbit k) ∧
      (∀ t i : E, z^(i+t).val=z^t.val*z^i.val) ∧
      (∀ m : Mask, good m → ∀ a : E → ℤ, relation z (fun i => (a i : ℚ)) →
        supp (fun i => (a i : ℚ))=cut m → (∀ d : ℕ, (∀ i, d ∣ (a i).natAbs) → d ≤ 1) →
        (∀ i, (a i : ℚ)=sign m i) ∨ (∀ i, (a i : ℚ)= -sign m i)) := by
  intro z hz
  refine ⟨characterized z hz,fun m h => ⟨(gradients z hz _).mpr ⟨_,rfl⟩,signMem _,
    multiples z hz m h⟩,
    member z hz,?_,?_,?_,?_,?_,?_,oriented z hz⟩
  · rw [allCuts,card_image_of_injective _ cutInj]; decide +kernel
  · rw [reps,card_image_of_injective _ firstInj]; simp
  · intro S h; obtain ⟨m,good,rfl⟩ := (characterized z hz S).mp ((member z hz S).mp h)
    obtain ⟨t,ht⟩ := ofClass m good; refine ⟨family m,⟨t,ht⟩,?_⟩
    rintro j ⟨u,hu⟩; exact (separate ..).mp ⟨_,comp hu (unrotate ht)⟩
  · intro j; apply (characterized z hz _).mpr
    exact ⟨_,(spec _).2.2.1.mpr ((by decide +kernel : ∀ i : O, yes (first i)=true) j),rfl⟩
  · intro k; rw [counts,repCount]; exact (by decide +kernel : ∀ k : Fin 8,
      (univ.filter (fun m : Mask => yes m && decide (weightN m.val=sizes k))).card=perSize k ∧
      (univ.filter (fun j : O => weightN (first j).val=sizes k)).card=perOrbit k) k
  · intro t i
    change z^((i.val+t.val)%21)=_
    have eq := pow_mod_orderOf z (i.val+t.val)
    rw [←hz.eq_orderOf] at eq; exact eq.trans ((pow_add ..).trans (mul_comm ..))
end MetaMathlibExt
