/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Filter Topology

/-- **Four fifths is the limiting best bias for telling which pile a stable split favored.**
Mark each of $2m$ distinct, ordered cards independently. Move the marked cards, in
original order, before the others, also kept in order. Only the resulting deck is seen.
Compare the output laws for mark probabilities $p$ and $1-p$, with $1/2\le p\le1$.
Their overlap $W$ is the sum of the smaller probabilities of each output. Among sets of
$k$ cards, only the initial segment produces the original deck. All other sets give
distinct decks, their single descent locating the cut. The original deck has equal mass
under both biases. This yields the sum below, with one prefix contribution at each size.
The exponential factor per two cards is $R=\max(p^2,4p(1-p))$: the displayed finite
bounds lose at most a linear factor on either side. For every tolerance, eventually
*every* bias achieving overlap no greater than at $4/5$ lies within that tolerance of
$4/5$. Thus observing only the deck, not the pile marks, changes the design: biases
arbitrarily close to one need not make the two directions easier to distinguish.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent card marks. The overlap
exponent and concentration of all optimal split biases are proved here. -/
theorem stable_split_direction_design :
    let M := fun (m k : ℕ) (p : ℝ) => p^(2*m-k)*(1-p)^k
    let W := fun (m : ℕ) (p : ℝ) => ∑ k∈range (2*m+1),(M m k p+
      (((2*m).choose k:ℝ)-1)*min (M m k p) (M m k (1-p)))
    let R := fun p : ℝ => max (p^2) (4*p*(1-p))
    (∀ (m : ℕ) (p : ℝ),p∈Icc (1/2:ℝ) 1 → (R p)^m≤(2*(m:ℝ)+1)*W m p ∧
      W m p≤(2*(m:ℝ)+2)*(R p)^m) ∧
      ∀ e : ℝ,0<e → ∀ᶠ m : ℕ in atTop,∀ p∈Icc (1/2:ℝ) 1,W m p≤W m (4/5) → |p-4/5|<e := by
  intro M W R
  have bound (m : ℕ) p (box : p∈Icc (1/2:ℝ) 1) :
      (R p)^m≤(2*(m:ℝ)+1)*W m p ∧ W m p≤(2*(m:ℝ)+2)*(R p)^m := by
    let n := 2*m; let q := 1-p
    have pp : 0≤p := by linarith [box.1]
    have pq : 0≤q := sub_nonneg.mpr box.2
    have qp : q≤p := by dsimp only [q]; linarith [box.1]
    let C := fun k => (n.choose k:ℝ); let A := fun k => M m k p; let B := fun k => M m k q
    let Z := fun k => A k+(C k-1)*min (A k) (B k)
    have c1 k (hk : k≤n) : 1≤C k := by
      change (1:ℝ)≤(n.choose k:ℝ); exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hk)
    have ap k : 0≤A k := mul_nonneg (pow_nonneg pp _) (pow_nonneg pq _)
    have b k : B k=q^(n-k)*p^k := by dsimp only [B,M,q,n]; ring_nf
    have bp k : 0≤B k := by rw [b]; positivity
    have less k (hk : k≤n) : A k≤Z k := le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (c1 k hk)) (le_min (ap k) (bp k)))
    have one k (hk : k≤n) : Z k≤W m p := by
      apply single_le_sum (s:=range (n+1)) (f:=Z) _ (mem_range.mpr (by omega))
      intro i hi; exact (ap i).trans (less i (Nat.le_of_lt_succ (mem_range.mp hi)))
    have endp : p^n≤W m p := by
      have h := (less 0 (Nat.zero_le n)).trans (one 0 (Nat.zero_le n)); simpa [A,M,n] using h
    have mid : C m*(p*q)^m≤W m p := by
      have am : A m=(p*q)^m := by dsimp only [A,M,q]; rw [show 2*m-m=m by omega,mul_pow]
      have bm : B m=(p*q)^m := by rw [b,show n-m=m by dsimp [n]; omega,mul_pow,mul_comm]
      have id : Z m=C m*(p*q)^m := by dsimp only [Z]; rw [am,bm,min_self]; ring
      rw [←id]; exact one m (by dsimp [n]; omega)
    have count : (4:ℝ)^m≤(2*(m:ℝ)+1)*C m := by
      have e := Nat.sum_range_choose n
      have upper := sum_le_sum (s:=range (n+1)) (fun i _ => Nat.choose_le_middle i n)
      rw [e] at upper; simp only [sum_const,card_range,smul_eq_mul] at upper
      have half : n/2=m := by dsimp [n]; omega
      rw [half,show (2:ℕ)^n=4^m by dsimp [n]; rw [pow_mul]; norm_num] at upper
      dsimp only [C,n]; dsimp only [n] at upper; exact_mod_cast upper
    have cm : (4*p*q)^m≤(2*(m:ℝ)+1)*W m p := by
      calc (4*p*q)^m=4^m*(p*q)^m := by rw [mul_assoc,mul_pow]
           _≤((2*(m:ℝ)+1)*C m)*(p*q)^m :=
             mul_le_mul_of_nonneg_right count (pow_nonneg (mul_nonneg pp pq) _)
           _≤_ := by rw [mul_assoc]; gcongr
    have low : (R p)^m≤(2*(m:ℝ)+1)*W m p := by
      have ww := (pow_nonneg pp n).trans endp
      dsimp only [R]; rcases le_total (p^2) (4*p*q) with h|h
      · rw [max_eq_right h]; exact cm
      · rw [max_eq_left h,←pow_mul]; nlinarith only [endp,mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) ww]
    let v := p*q
    have vp : 0≤v := mul_nonneg pp pq
    have upper k (hk : k≤n) : Z k≤p^n+C k*v^m := by
      have ak : A k≤p^n := by
        calc A k≤p^(n-k)*p^k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pq qp k) (pow_nonneg pp _)
             _=p^n := by rw [←pow_add,Nat.sub_add_cancel hk]
      have product : A k*B k=(v^m)^2 := by
        rw [b]; change (p^(n-k)*q^k)*(q^(n-k)*p^k)=_
        calc _=(p*q)^(n-k)*(p*q)^k := by simp only [mul_pow]; ring
             _=_ := by
               rw [←pow_add,Nat.sub_add_cancel hk]; dsimp only [n,v]; rw [mul_comm 2 m,pow_mul]
      have tiny : min (A k) (B k)≤v^m := by
        by_contra! impossible; rw [lt_min_iff] at impossible
        have gt := mul_lt_mul_of_pos_left impossible.2 ((pow_nonneg vp _).trans_lt impossible.1)
        nlinarith only [gt,product,mul_nonneg (pow_nonneg vp m) (sub_nonneg.mpr impossible.1.le)]
      dsimp only [Z]; exact add_le_add ak (calc
        _≤(C k-1)*v^m := mul_le_mul_of_nonneg_left tiny (sub_nonneg.mpr (c1 k hk))
        _≤_ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg vp m))
    have sumC : (∑ k∈range (n+1),C k)=(2:ℝ)^n := by
      dsimp only [C]; exact_mod_cast Nat.sum_range_choose n
    have all := sum_le_sum (s:=range (n+1)) (fun k hk => upper k (by simpa using hk))
    have tail : (∑ i∈range (n+1),(p^n+C i*v^m))=((n+1:ℕ):ℝ)*p^n+(2:ℝ)^n*v^m := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul,sumC]
    rw [tail] at all
    have rp : p^n≤(R p)^m := by
      rw [show p^n=(p^2)^m by dsimp [n]; rw [pow_mul]]
      exact pow_le_pow_left₀ (sq_nonneg p) (le_max_left ..) m
    have rv : (2:ℝ)^n*v^m≤(R p)^m := by
      rw [show (2:ℝ)^n=4^m by dsimp [n]; rw [pow_mul]; norm_num,←mul_pow]
      apply pow_le_pow_left₀ (by positivity); change 4*(p*q)≤max (p^2) (4*p*q); rw [←mul_assoc]
      exact le_max_right ..
    refine ⟨low,all.trans ?_⟩; push_cast; dsimp only [n]; push_cast
    nlinarith only [rp,rv,mul_nonneg (by positivity : 0≤(2*(m:ℝ))) (sub_nonneg.mpr rp)]
  refine ⟨bound,?_⟩; intro e pe
  let u := (16/25:ℝ)+4/5*e; let z := (16/25:ℝ)/u
  have big : 16/25<u := by dsimp only [u]; linarith
  have up : 0<u := by linarith
  have zp : 0≤z := (div_pos (by norm_num) up).le
  have zu : z<1 := (div_lt_one up).mpr big
  have limit := tendsto_pow_const_mul_const_pow_of_lt_one 2 zp zu
  have ev := (Metric.tendsto_nhds.mp limit (1/12) (by norm_num))
  filter_upwards [ev,eventually_ge_atTop 1] with m hm mn
  intro p box good; by_contra! far; have h := bound m p box
  have best := (bound m (4/5) (by constructor <;> norm_num)).2
  have opt : R (4/5)=16/25 := by norm_num [R]
  rw [opt] at best
  have gap : u≤R p := by
    rcases le_total p (4/5) with low|high
    · rw [abs_of_nonpos (sub_nonpos.mpr low)] at far; apply le_trans _ (le_max_right ..)
      dsimp only [u]
      nlinarith only [far,mul_nonneg (sub_nonneg.mpr low) (show 0≤p-2/5 by linarith [box.1])]
    · rw [abs_of_nonneg (sub_nonneg.mpr high)] at far; apply le_trans _ (le_max_left ..)
      dsimp only [u]; nlinarith only [far,mul_nonneg (sub_nonneg.mpr high) (show 0≤p by linarith)]
  have pp := pow_le_pow_left₀ up.le gap m
  have main := (pp.trans h.1).trans (mul_le_mul_of_nonneg_left (good.trans best) (by positivity))
  have cast : (1:ℝ)≤m := by exact_mod_cast mn
  have coeff : (2*(m:ℝ)+1)*(2*m+2)≤12*(m:ℝ)^2 := by
    nlinarith only [cast,mul_nonneg (sub_nonneg.mpr cast) (show (0:ℝ)≤m+1 by positivity)]
  have id : (16/25:ℝ)^m=z^m*u^m := by rw [←mul_pow,div_mul_cancel₀ _ up.ne']
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg zp _))] at hm
  have f : u^m≤12*(m:ℝ)^2*z^m*u^m := by
    rw [id] at main; nlinarith only [main,mul_nonneg (sub_nonneg.mpr coeff)
      (mul_nonneg (pow_nonneg zp m) (pow_nonneg up.le m))]
  have fin : (1:ℝ)≤12*(m:ℝ)^2*z^m := (mul_le_mul_iff_left₀ (pow_pos up m)).mp (by simpa using f)
  linarith only [fin,hm]

end MathlibExt.Probability
