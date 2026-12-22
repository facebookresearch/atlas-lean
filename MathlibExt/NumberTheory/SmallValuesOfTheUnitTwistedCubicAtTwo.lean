/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic

namespace MetaMathlibExt
namespace StanfordTwist
public def form (a b : ℤ) := ((a + 3*b)*a + 6*b*b)*a + 2*b^3
public def points : List (ℤ × ℤ × ℤ) :=
  [(-2,5,2), (-21,52,47), (-473,1171,624), (-3496,8655,-8146), (-14457,35791,25724)]
public abbrev A := QuadraticAlgebra ℤ 2 0
private lemma coeff (a b : ℤ) :
    (((⟨1,1⟩ : A) * (⟨a,b⟩ : A)^3).im) = form a b := by
  simp [pow_succ, form]; ring
private lemma monoF (b : ℤ) : Monotone (fun a => form a b) := by
  apply monotone_int_of_le_succ; intro a; dsimp [form]
  nlinarith only [sq_nonneg (2*(a+b)+1),sq_nonneg b]
private lemma hom (a b c : ℤ) : form (a*c) (b*c) = c^3 * form a b := by unfold form; ring
private lemma lower (a b h q L : ℤ) (hl : 0 < L) (hb : L ≤ b) (hq : 0 < q)
    (neg : form h q < 0) (bar : L ^ 2 * form h q < -q ^ 3) (near : -b ≤ form a b) :
    h*b < a*q := by
  by_contra! e
  have c := monoF (b*q) e
  change form (a*q) (b*q) ≤ form (h*b) (b*q) at c
  rw [hom, mul_comm b q, hom] at c
  have le : L^2 ≤ b^2 := by gcongr
  have z := lt_of_le_of_lt (mul_le_mul_of_nonpos_right le neg.le) bar
  have p := mul_lt_mul_of_pos_left z (show 0 < b by omega)
  have w := mul_le_mul_of_nonneg_left near (show 0 ≤ q^3 by positivity)
  nlinarith only [c,p,w]
private lemma upper (a b h q L : ℤ) (hl : 0 < L) (hb : L ≤ b) (hq : 0 < q)
    (pos : 0 < form h q) (bar : q ^ 3 < L ^ 2 * form h q) (near : form a b ≤ b) :
    a*q < h*b := by
  by_contra! e
  have c := monoF (b*q) e
  change form (h*b) (b*q) ≤ form (a*q) (b*q) at c
  conv_lhs at c => rw [mul_comm b q, hom]
  rw [hom] at c
  have le : L^2 ≤ b^2 := by gcongr
  have z := lt_of_lt_of_le bar (mul_le_mul_of_nonneg_right le pos.le)
  have p := mul_lt_mul_of_pos_left z (show 0 < b by omega)
  have w := mul_le_mul_of_nonneg_left near (show 0 ≤ q^3 by positivity)
  nlinarith only [c,p,w]
private lemma sector (a b h q u v L H : ℤ) (hL : 0 < L)
    (hb : L ≤ b ∧ b ≤ H) (hq : 0 < q) (hv : 0 < v) (det : q * u - h * v = 1)
    (neg : form h q < 0) (lb : L ^ 2 * form h q < -q ^ 3)
    (pos : 0 < form u v) (ub : v ^ 3 < L ^ 2 * form u v)
    (tab : ∀ i : Fin (H/q).toNat.succ, ∀ j : Fin (H/v).toNat.succ,
      let a' := h*i.val + u*j.val
      let b' := q*i.val + v*j.val
      (0 : ℤ) < i.val → (0 : ℤ) < j.val → L ≤ b' → b' ≤ H → |form a' b'| ≤ b' →
        (a',b',form a' b') ∈ points)
    (hn : |form a b| ≤ b) : (a,b,form a b) ∈ points := by
  have lr := abs_le.mp hn
  let i := u*b-a*v; let j := a*q-h*b
  have ip : 0 < i := sub_pos.mpr (upper a b u v L hL hb.1 hv pos ub lr.2)
  have jp : 0 < j := sub_pos.mpr (lower a b h q L hL hb.1 hq neg lb lr.1)
  have ea : h*i + u*j = a := by dsimp [i,j]; linear_combination a*det
  have eb : q*i + v*j = b := by dsimp [i,j]; linear_combination b*det
  have ib : i ≤ H/q :=
    (Int.le_ediv_iff_mul_le hq).mpr (by nlinarith only [eb,hb.2,mul_nonneg hv.le jp.le])
  have jb : j ≤ H/v :=
    (Int.le_ediv_iff_mul_le hv).mpr (by nlinarith only [eb,hb.2,mul_nonneg hq.le ip.le])
  let I : Fin (H/q).toNat.succ := ⟨i.toNat,by omega⟩
  let J : Fin (H/v).toNat.succ := ⟨j.toNat,by omega⟩
  have eI : (I.val : ℤ) = i := Int.toNat_of_nonneg ip.le
  have eJ : (J.val : ℤ) = j := Int.toNat_of_nonneg jp.le
  have z := tab I J
  simp only [eI,eJ,ea,eb] at z
  exact z ip jp hb.1 hb.2 hn
private lemma census (a b : ℤ) (lo : 1 ≤ b) (hi : b ≤ 100000)
    (small : |form a b| ≤ b) : (a,b,form a b) ∈ points := by
  by_cases h0 : b ≤ 1
  · exact sector a b (-1) 1 (0) 1 1 1 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h1 : b ≤ 3
  · exact sector a b (-1) 2 (-1) 3 2 3 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h2 : b ≤ 7
  · exact sector a b (-1) 2 (-1) 3 4 7 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h3 : b ≤ 15
  · exact sector a b (-9) 22 (-2) 5 8 15 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h4 : b ≤ 31
  · exact sector a b (-15) 37 (-2) 5 16 31 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h5 : b ≤ 63
  · exact sector a b (-19) 47 (-2) 5 32 63 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h6 : b ≤ 127
  · exact sector a b (-40) 99 (-21) 52 64 127 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h7 : b ≤ 255
  · exact sector a b (-61) 151 (-21) 52 128 255 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h8 : b ≤ 511
  · exact sector a b (-82) 203 (-103) 255 256 511 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h9 : b ≤ 1023
  · exact sector a b (-185) 458 (-288) 713 512 1023 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h10 : b ≤ 2047
  · exact sector a b (-185) 458 (-288) 713 1024 2047 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h11 : b ≤ 4095
  · exact sector a b (-2077) 5142 (-473) 1171 2048 4095 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h12 : b ≤ 8191
  · exact sector a b (-3023) 7484 (-473) 1171 4096 8191 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h13 : b ≤ 16383
  · exact sector a b (-3023) 7484 (-473) 1171 8192 16383 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h14 : b ≤ 32767
  · exact sector a b (-3496) 8655 (-10961) 27136 16384 32767 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  by_cases h15 : b ≤ 65535
  · exact sector a b (-3496) 8655 (-10961) 27136 32768 65535 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
  exact sector a b (-46867) 116028 (-14457) 35791 65536 100000 (by decide) ⟨by omega,by omega⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) small
private lemma facts (a b w : ℤ) (h : (a, b, w) ∈ points) :
    w = form a b ∧ |w| ≤ b ∧ 2*b ≤ 5*|w| ∧
    (2*b = 5*|w| ↔ a = -2 ∧ b = 5) := by
  simp only [points,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h <;> cases h <;> decide +kernel
end StanfordTwist
open StanfordTwist

/-- **Small values of the unit-twisted cubic at two.**
Let $F(a,b)=a^3+3a^2b+6ab^2+2b^3$. For all integers $a,b$, $F(a,b)$ is the coefficient of
$\sqrt2$ in $(1+\sqrt2)(a+b\sqrt2)^3$, computed in $\mathbb{Z}[\sqrt2]$. For integers $a,b$
with $1\le b\le100000$, $|F(a,b)|\le b$ holds if and only if $(a,b,F(a,b))$ is one of
$(-2,5,2)$, $(-21,52,47)$, $(-473,1171,624)$, $(-3496,8655,-8146)$, $(-14457,35791,25724)$;
moreover $2b\le5|F(a,b)|$, with equality if and only if $(a,b)=(-2,5)$.

Source: Brian Conrad, Stanford Math 154, *Diophantine applications of class groups*,
[§1, pp. 1–2](https://math.stanford.edu/~conrad/154Page/handouts/unitPicex.pdf#page=2).
The handout obtains the unit-twisted cubic; the bounded classification
and sharp ratio are derived here. -/
public theorem small_values_of_the_unit_twisted_cubic_at_two :
    (∀ a b : ℤ, (((⟨1,1⟩ : A) * (⟨a,b⟩ : A)^3).im) = form a b) ∧
    (∀ a b : ℤ, 1 ≤ b → b ≤ 100000 →
      (|form a b| ≤ b ↔ (a,b,form a b) ∈ points) ∧
      2*b ≤ 5*|form a b| ∧ (2*b = 5*|form a b| ↔ a = -2 ∧ b = 5)) := by
  refine ⟨coeff, fun a b lo hi => ?_⟩
  by_cases h : |form a b| ≤ b
  · have m := census a b lo hi h
    have f := facts a b _ m
    exact ⟨iff_of_true h m,f.2.2⟩
  · have ne : (a,b,form a b) ∉ points := fun m => h (facts a b _ m).2.1
    exact ⟨iff_of_false h ne, by omega, by
      constructor
      · omega
      · rintro ⟨rfl, rfl⟩
        decide⟩
end MetaMathlibExt
