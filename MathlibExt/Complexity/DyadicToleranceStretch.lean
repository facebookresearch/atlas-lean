/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Three dyadic gap bins identify an unknown geometric tolerance and an integer stretch.**
A gap of integer size $d$ passes with probability $1-q^d$, with $0<q<1$. A second arm
multiplies all gaps by the same unknown integer $m\ge2$ before applying that tolerance.
The gap law gives positive mass to each of $1,2,4$. Divide each named
second-arm bin frequency by its first-arm frequency; each arm may have lost its pass rate.
Thus the three ratios are proportional to $(1-q^{md})/(1-q^d)$ with a common unknown
positive gain. They identify $q,m$ and the gain. In contrast, at *every* larger candidate
stretch, two different tolerance parameters can reproduce the first two ratios by changing
the gain. One lies strictly below the reference $q$ and the other strictly above it. This
is an ambiguity in the ratio profile, with no gap law or pass totals presumed known.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The geometric-tolerance stretch calibration and two-sided ambiguity are derived here. -/
theorem dyadic_tolerance_stretch (m : ℕ) (q g : ℝ) (many : 2 ≤ m) (pq : q ∈ Ioo (0 : ℝ) 1)
    (pg : 0 < g) :
    let read := fun (m : ℕ) (q g : ℝ) (d : ℕ) => g*(1-(q^m)^d)/(1-q^d)
    let two := fun n t G => read n t G 1=read m q g 1 ∧ read n t G 2=read m q g 2
    (∀ n : ℕ,∀ t ∈ Ioo (0:ℝ) 1,∀ G>0,2≤n →
      ((two n t G ∧ read n t G 4=read m q g 4) ↔ n=m ∧ t=q ∧ G=g)) ∧
      ∀ n>m,∃ u ∈ Ioo (0:ℝ) q,∃ v ∈ Ioo q 1,(∃ G>0,two n u G) ∧ (∃ H>0,two n v H) := by
  intro read two
  let ratio := fun (n : ℕ) (x : ℝ) => (1+x^n)/(1+x)
  have live n x G d (hn : 0<n) (hx : x ∈ Ioo (0:ℝ) 1) (hG : 0<G) (hd : 0<d) : 0<read n x G d := by
    apply div_pos (mul_pos hG (sub_pos.mpr ?_)) (sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hd.ne'))
    exact pow_lt_one₀ (pow_nonneg hx.1.le n) (pow_lt_one₀ hx.1.le hx.2 hn.ne') hd.ne'
  have dbl n x G d (hn : 0<n) (hx : x ∈ Ioo (0:ℝ) 1) (hG : 0<G) (hd : 0<d) :
      read n x G (d+d)/read n x G d=(1+(x^n)^d)/(1+x^d) := by
    have a := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hd.ne'); have y := pow_pos hx.1 n
    have b := sub_pos.mpr (pow_lt_one₀ y.le (pow_lt_one₀ hx.1.le hx.2 hn.ne') hd.ne')
    have c := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by omega : d+d≠0))
    have algebra (u v G : ℝ) (u1 : 0<1-u) (u0 : 0<u) (v1 : 0<1-v) (G0 : 0<G) :
        (G*(1-v*v)/(1-u*u))/(G*(1-v)/(1-u))=(1+v)/(1+u) := by
      have d : 1-u*u=(1-u)*(1+u) := by ring
      rw [d]; field_simp [u1.ne',v1.ne',G0.ne',(add_pos zero_lt_one u0).ne']; ring
    dsimp only [read]; simp only [pow_add]; exact algebra _ _ _ a (pow_pos hx.1 d) b hG
  have at1 n x G (hn : 0<n) (hx : x∈Ioo (0:ℝ) 1) (hG : 0<G) :
      read n x G 2/read n x G 1=ratio n x := by
    simpa only [pow_one] using dbl n x G 1 hn hx hG (by decide)
  have goal n x G (hn : 0<n) (hx : x ∈ Ioo (0:ℝ) 1) (hG : 0<G) :
      two n x G ↔ read n x G 1=read m q g 1 ∧ ratio n x=ratio m q := by
    have u := at1 n x G hn hx hG; have v := at1 m q g (by omega) pq pg
    constructor
    · rintro ⟨a,b⟩; rw [a,b,v] at u; exact ⟨a,u.symm⟩
    · rintro ⟨a,b⟩; rw [a,b,←v] at u
      exact ⟨a,(div_left_inj₀ (live _ _ _ _ (by omega) pq pg (by decide)).ne').mp u⟩
  have scale n x (hn : 0<n) (hx : x ∈ Ioo (0:ℝ) 1) (e : ratio n x=ratio m q) : ∃ G>0,two n x G := by
    let G := read m q g 1/read n x 1 1
    have pr := live m q g 1 (by omega) pq pg (by decide)
    have pd := live n x 1 1 hn hx zero_lt_one (by decide)
    refine ⟨G,div_pos pr pd,(goal _ _ _ hn hx (div_pos pr pd)).mpr ⟨?_,e⟩⟩
    have z := div_mul_cancel₀ (read m q g 1) pd.ne'; change G*read n x 1 1=read m q g 1 at z
    dsimp only [read] at z ⊢; linear_combination z
  let r := ratio m q
  have pr : 0<r := div_pos (by positivity [pq.1]) (by positivity [pq.1])
  have r1 : r<1 := (div_lt_one (by positivity [pq.1])).mpr (by
    have z := pow_lt_pow_right_of_lt_one₀ pq.1 pq.2 (by omega : 1<m); linarith only [z,pow_one q])
  constructor
  · intro n t ht G hG hn; constructor
    · rintro ⟨pair,quad⟩; obtain ⟨e,shape⟩ := (goal _ _ _ (by omega) ht hG).mp pair
      have sq := dbl n t G 2 (by omega) ht hG (by decide)
      have base := dbl m q g 2 (by omega) pq pg (by decide)
      change read n t G 4/read n t G 2=_ at sq; rw [quad,pair.2,base] at sq
      have eq := (div_eq_div_iff (by positivity [pq.1]) (by positivity [ht.1])).mp sq
      have l : 1+t^n=r*(1+t) := (div_eq_iff (by positivity [ht.1])).mp shape
      have h : 1+q^m=r*(1+q) := (div_eq_iff (by positivity [pq.1])).mp rfl
      have T : t^n=r*(1+t)-1 := by linarith only [l]
      have Q : q^m=r*(1+q)-1 := by linarith only [h]
      rw [T,Q] at eq
      have sep : (t-q)*(r-1)*(t+q+r*(1-t*q))=0 := by linear_combination -eq/2
      have prod : t*q<1 := (mul_lt_mul_of_pos_left pq.2 ht.1).trans_le (by simpa using ht.2.le)
      have e1 := (mul_eq_zero.mp sep).resolve_right
        (add_pos (add_pos ht.1 pq.1) (mul_pos pr (sub_pos.mpr prod))).ne'
      have same := sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right (sub_ne_zero.mpr r1.ne))
      subst t; have powers : q^n=q^m := by linarith only [l,h]
      have size := (pow_right_strictAnti₀ pq.1 pq.2).injective powers
      subst n; dsimp only [read] at e
      rw [div_left_inj₀ (sub_pos.mpr (pow_lt_one₀ pq.1.le pq.2 (by decide : 1≠0))).ne'] at e
      have d : 0<1-(q^m)^1 := by
        simpa only [pow_one] using sub_pos.mpr (pow_lt_one₀ pq.1.le pq.2 (by omega : m≠0))
      exact ⟨rfl,rfl,mul_right_cancel₀ d.ne' e⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,rfl⟩
  · intro n mn; have low : ratio n q<r := by
      apply div_lt_div_of_pos_right _ (by positivity [pq.1])
      linarith only [pow_lt_pow_right_of_lt_one₀ pq.1 pq.2 mn]
    have cont : ContinuousOn (ratio n) (Icc 0 1) := by
      apply ContinuousOn.div (by fun_prop) (by fun_prop); intro x hx; positivity [hx.1]
    have zero : ratio n 0=1 := by simp [ratio,zero_pow (by omega : n≠0)]
    have one : ratio n 1=1 := by norm_num [ratio]
    obtain ⟨u,hu,e⟩ := intermediate_value_Icc' pq.1.le (cont.mono (Icc_subset_Icc le_rfl pq.2.le))
      (show r∈Icc (ratio n q) (ratio n 0) by rw [zero]; exact ⟨low.le,r1.le⟩)
    obtain ⟨v,hv,f⟩ := intermediate_value_Icc pq.2.le (cont.mono (Icc_subset_Icc pq.1.le le_rfl))
      (show r∈Icc (ratio n q) (ratio n 1) by rw [one]; exact ⟨low.le,r1.le⟩)
    have uz : 0<u := lt_of_le_of_ne hu.1 (by rintro rfl; rw [zero] at e; exact r1.ne e.symm)
    have uq : u<q := lt_of_le_of_ne hu.2 (by rintro rfl; exact low.ne e)
    have qv : q<v := lt_of_le_of_ne hv.1 (by rintro rfl; exact low.ne f)
    have v1 : v<1 := lt_of_le_of_ne hv.2 (by rintro rfl; rw [one] at f; exact r1.ne f.symm)
    exact ⟨u,⟨uz,uq⟩,v,⟨qv,v1⟩,scale _ _ (by omega) ⟨uz,uq.trans pq.2⟩ e,
      scale _ _ (by omega) ⟨pq.1.trans qv,v1⟩ f⟩

end MathlibExt.Probability
