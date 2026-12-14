/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **When randomizing one report helps two opposed rare-event decisions.**
Compress a high, middle or low report into one bit. The positive and negative states have
respective report laws $(h,m,l)$ and $(H,M,L)$. A recipient with positive-state prior $p<1/2$
guesses positive on one; a recipient with negative-state prior $q<1/2$ guesses negative on
zero. Compare each with always guessing the common state. Assume all cell probabilities are
positive and both rows sum to one. Alone the high report helps the first recipient by $A>0$
and the low report helps the second by $C>0$; assigning the middle report to those respective
rare decisions costs $B,D>0$. A guaranteed improvement $e$ is feasible exactly if $e\le A,C$
and $D(A-e)+B(C-e)\ge BD$. Strict improvement for both is possible deterministically exactly
if $A>B$ or $C>D$, whereas a randomized bit suffices exactly if $DA+BC>BD$.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §7.3, pp. 122–123, for binary decisions based on an observation.
Proved here: the simultaneous improvement region and the deterministic versus private-coin gap.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conflicting_prior_bit_router {p q h m l H M L : ℝ}
    (pp : 0 < p) (pq : 0 < q) (rp : p < 1 / 2) (rq : q < 1 / 2)
    (ph : 0 < h) (pl : 0 < l) (pH : 0 < H) (pL : 0 < L)
    (plusLaw : h + m + l = 1) (minusLaw : H + M + L = 1)
    (a : (1 - p) * H < p * h) (b : p * m < (1 - p) * M) (c : (1 - q) * l < q * L)
    (d : q * M < (1 - q) * m) :
    let A := p*h-(1-p)*H; let B := (1-p)*M-p*m
    let C := q*L-(1-q)*l; let D := (1-q)*m-q*M
    let left := fun x t y => p*(h*x+m*t+l*y)-(1-p)*(H*x+M*t+L*y)
    let right := fun x t y => q*(1-(H*x+M*t+L*y))-(1-q)*(1-(h*x+m*t+l*y))
    let box := Set.Icc (0:ℝ) 1
    let bit := ({0,1} : Set ℝ)
    (∀ e : ℝ, (∃ x∈box, ∃ t∈box, ∃ y∈box, e≤left x t y ∧ e≤right x t y) ↔
      e≤A ∧ e≤C ∧ B*D≤D*(A-e)+B*(C-e)) ∧
      ((∃ x∈box, ∃ t∈box, ∃ y∈box, 0<left x t y ∧ 0<right x t y) ↔ B*D<D*A+B*C) ∧
      ((∃ x∈bit, ∃ t∈bit, ∃ y∈bit, 0<left x t y ∧ 0<right x t y) ↔ B<A ∨ D<C) := by
  let A := p*h-(1-p)*H; let B := (1-p)*M-p*m
  let C := q*L-(1-q)*l; let D := (1-q)*m-q*M
  let U := fun x t y => p*(h*x+m*t+l*y)-(1-p)*(H*x+M*t+L*y)
  let V := fun x t y => q*(1-(H*x+M*t+L*y))-(1-q)*(1-(h*x+m*t+l*y))
  have ap : 0<A := sub_pos.mpr a; have bp : 0<B := sub_pos.mpr b
  have cp : 0<C := sub_pos.mpr c; have dp : 0<D := sub_pos.mpr d
  have high : 0<(1-q)*h-q*H := by
    have hp : H<h := by
      by_contra! bad
      nlinarith only [a,mul_pos (show 0<1-2*p by linarith) pH,mul_le_mul_of_nonneg_left bad pp.le]
    nlinarith only [mul_pos (sub_pos.mpr hp) pq,mul_pos (show 0<1-2*q by linarith) ph]
  have low : 0<(1-p)*L-p*l := by
    have lp : l<L := by
      by_contra! bad
      nlinarith only [c,mul_pos (show 0<1-2*q by linarith) pl,mul_le_mul_of_nonneg_left bad pq.le]
    nlinarith only [mul_pos (sub_pos.mpr lp) pp,mul_pos (show 0<1-2*p by linarith) pL]
  have dom {x t y : ℝ} (hx : x≤1) (hy : 0≤y) : U x t y≤A-B*t ∧ V x t y≤C-D*(1-t) := by
    dsimp [U,V,A,B,C,D] at *
    refine ⟨by nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr hx),mul_nonneg low.le hy],?_⟩
    nlinarith only [mul_nonneg high.le (sub_nonneg.mpr hx),mul_nonneg cp.le hy,
      congrArg (fun u : ℝ => (1-q)*u) plusLaw,congrArg (fun u : ℝ => q*u) minusLaw]
  have atU (t : ℝ) : U 1 t 0=A-B*t := by dsimp [U,A,B]; ring
  have atV (t : ℝ) : V 1 t 0=C-D*(1-t) := by
    dsimp [V,C,D]; linear_combination (1-q)*plusLaw-q*minusLaw
  have slopes {x t y e : ℝ} (hx : x≤1) (hy : 0≤y) (u : e≤U x t y) (v : e≤V x t y) :
      B*D≤D*(A-e)+B*(C-e) := by
    obtain ⟨h1,h2⟩ := dom (t:=t) hx hy
    nlinarith only [mul_le_mul_of_nonneg_left (u.trans h1) dp.le,
      mul_le_mul_of_nonneg_left (v.trans h2) bp.le]
  let box := Set.Icc (0:ℝ) 1
  have feasible (e : ℝ) : (∃ x∈box, ∃ t∈box, ∃ y∈box, e≤U x t y ∧ e≤V x t y) ↔
      e≤A ∧ e≤C ∧ B*D≤D*(A-e)+B*(C-e) := by
    constructor
    · rintro ⟨x,hx,t,ht,y,hy,u,v⟩; obtain ⟨s,r⟩ := dom (t:=t) hx.2 hy.1
      exact ⟨by linarith [mul_nonneg bp.le ht.1],
        by linarith [mul_nonneg dp.le (sub_nonneg.mpr ht.2)],
        slopes hx.2 hy.1 u v⟩
    · rintro ⟨ea,ec,hull⟩; let t := min 1 ((A-e)/B)
      have pos : 0≤t := le_min zero_le_one (div_nonneg (sub_nonneg.mpr ea) bp.le)
      refine ⟨1,⟨zero_le_one,le_rfl⟩,t,⟨pos,min_le_left _ _⟩,0,⟨le_rfl,zero_le_one⟩,?_,?_⟩
      · rw [atU]; have s := (le_div_iff₀ bp).mp (min_le_right 1 ((A-e)/B)); change t*B≤A-e at s
        linarith
      · rw [atV]; rcases le_total 1 ((A-e)/B) with s|s
        · rw [show t=1 from min_eq_left s]; linarith
        · rw [show t=(A-e)/B from min_eq_right s]
          apply (le_of_mul_le_mul_left _ bp)
          field_simp [bp.ne']; nlinarith only [hull]
  refine ⟨feasible,⟨?_,?_⟩,?_⟩
  · rintro ⟨x,hx,t,ht,y,hy,u,v⟩
    have g := (feasible (min (U x t y) (V x t y))).mp
      ⟨x,hx,t,ht,y,hy,min_le_left _ _,min_le_right _ _⟩
    nlinarith only [g.2.2,mul_pos (add_pos dp bp) (lt_min u v)]
  · intro S; let e := min A (min C ((D*A+B*C-B*D)/(B+D)))
    have ep : 0<e := lt_min ap (lt_min cp (div_pos (sub_pos.mpr S) (add_pos bp dp)))
    have bound : e≤(D*A+B*C-B*D)/(B+D) := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨x,hx,t,ht,y,hy,u,v⟩ := (feasible e).mpr ⟨min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      by nlinarith only [(le_div_iff₀ (add_pos bp dp)).mp bound]⟩
    exact ⟨x,hx,t,ht,y,hy,ep.trans_le u,ep.trans_le v⟩
  · constructor
    · rintro ⟨x,hx,t,ht,y,hy,u,v⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ht hy
      have xx : x≤1 := hx.elim (by rintro rfl; norm_num) (by rintro rfl; norm_num)
      have yy : 0≤y := hy.elim (by rintro rfl; norm_num) (by rintro rfl; norm_num)
      obtain ⟨s,r⟩ := dom (t:=t) xx yy
      rcases ht with rfl|rfl
      · exact Or.inr (by change 0<V x 0 y at v; linarith only [v,r])
      · exact Or.inl (by change 0<U x 1 y at u; linarith only [u,s])
    · rintro (lt|lt)
      · exact ⟨1,by simp,1,by simp,0,by simp,by change 0<U 1 1 0; rw [atU]; linarith,
          by change 0<V 1 1 0; rw [atV]; linarith⟩
      · exact ⟨1,by simp,0,by simp,0,by simp,by change 0<U 1 0 0; rw [atU]; linarith,
          by change 0<V 1 0 0; rw [atV]; linarith⟩

end InformationTheory
