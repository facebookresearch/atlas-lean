/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Delay range for clocks cancelling an alternating mode to third order

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan considers walk sampling over multiple steps. The delay interval
for a clock flattening the alternating mode is derived here.
-/

@[expose] public section

namespace MathlibExt.Probability.ParityFlatClockMeanRange
open Finset

/-- **The first two raw moments of a probability law on even clock ages.**
At cap $H$ in half-ticks, the possible ages are $2i$ for $0≤i≤H$. The weights are
indexed by the half-tick and may vanish. Reflection about an odd deadline $K=2H+1$
turns this same grid into all allowed odd ages by replacing $2i$ with $K-2i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies random-walk sampling at successive times. The clock
moment constraints are modeled here. -/
def evenLaw (H : ℕ) (m s : ℝ) := ∃ p : Fin (H+1) → ℝ, (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
  (∑ i,p i*(2*(i.val:ℝ)))=m ∧ (∑ i,p i*(2*(i.val:ℝ))^2)=s

private theorem mix {H : ℕ} {a b c d : ℝ} (p : evenLaw H a b) (q : evenLaw H c d)
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : evenLaw H ((1 - t) * a + t * c) ((1 - t) * b + t * d) := by
  obtain ⟨f,hf,sf,mf,vf⟩ := p; obtain ⟨g,hg,sg,mg,vg⟩ := q
  refine ⟨fun i ↦ (1-t)*f i+t*g i,fun i ↦ add_nonneg (mul_nonneg (by linarith) (hf i))
      (mul_nonneg lo (hg i)),?_,?_,?_⟩ <;>
    simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum,sf,sg,mf,mg,vf,vg,mul_one]; ring

private theorem atom (H : ℕ) (j : Fin (H + 1)) : evenLaw H (2 * (j.val : ℝ)) ((2 * (j.val : ℝ))
    ^ 2) := by
  classical
  refine ⟨fun i ↦ if i=j then 1 else 0,?_,?_,?_,?_⟩
  · intro i; dsimp; split_ifs <;> norm_num
  all_goals simp [ite_mul]


private theorem bounds {H : ℕ} {m s : ℝ} (p : evenLaw H m s) : 2*m≤s ∧ s≤(2*(H:ℝ))*m := by
  obtain ⟨f,hf,_,hm,hs⟩ := p
  rw [←hm,←hs,mul_sum,mul_sum]; constructor
  · apply sum_le_sum; intro i _; by_cases zero : i.val=0
    · simp [zero]
    · have one : (1:ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
      have sq : 2*(2*(i.val:ℝ))≤(2*(i.val:ℝ))^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr one) (show 0≤(i.val:ℝ) by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left sq (hf i)]
  · apply sum_le_sum; intro i _; have cap : (i.val:ℝ)≤H := by exact_mod_cast (show i.val≤H by omega)
    have sq := mul_le_mul_of_nonneg_left cap (show 0≤(i.val:ℝ) by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left sq (hf i)]

/-- **Parity balance through quadratic moments gives an exact deadline-dependent delay interval.**
Fix an odd deadline $K=2H+1≥5$. A clock gives equal probability to each parity and has
the same conditional first and second raw moments on either parity. Equivalently its
probability-generating polynomial has a zero of order at least three at minus one.
The attainable expected delays form the entire closed interval from $K/(K-1)$ to its
reflection $K-K/(K-1)$. In the formalization the odd ages are reflected onto the even
grid: if their first two moments are $m,s$, the reflected ones are $K-m,K^2-2Km+s$.
No ages outside the deadline or negative probabilities are used to fill the interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan uses walks to generate dependent samples. The exact delay range
for a clock with parity-balanced moments is derived here. -/
theorem interval (H : ℕ) (h : 2 ≤ H) (m : ℝ) :
    let K := 2*(H:ℝ)+1; let L := K/(K-1)
    (∃ s,evenLaw H m s ∧ evenLaw H (K-m) (K^2-2*K*m+s)) ↔ L≤m ∧ m≤K-L := by
  intro K L
  let fit := fun u : ℝ ↦ ∃ s,evenLaw H u s ∧ evenLaw H (K-u) (K^2-2*K*u+s)
  have cap : (2:ℝ)≤H := by exact_mod_cast h
  have big : 5≤K := by dsimp [K]; linarith
  have kp : 0<K-1 := by linarith
  have id : L*(K-1)=K := div_mul_cancel₀ _ kp.ne'
  have lower {u} (v : fit u) : L≤u := by
    obtain ⟨s,p,q⟩ := v; have aa := (bounds p).1; have bb := (bounds q).2
    rw [show 2*(H:ℝ)=K-1 by dsimp [K]; ring] at bb
    apply (div_le_iff₀ kp).2; nlinarith only [aa,bb]
  have reflect {u} (v : fit u) : fit (K-u) := by
    obtain ⟨s,p,q⟩ := v; exact ⟨_,q,by convert p using 1 <;> ring⟩
  have lp : 0<L := div_pos (by linarith) kp
  have two : L≤2 := by apply (div_le_iff₀ kp).2; linarith
  have corner : fit L := by
    let u : Fin (H+1) := ⟨0,by omega⟩
    let v : Fin (H+1) := ⟨1,by omega⟩
    let w : Fin (H+1) := ⟨H,by omega⟩
    have z : evenLaw H 0 0 := by simpa [u] using atom H u
    have o : evenLaw H 2 4 := by convert atom H v using 1 <;> norm_num [v]
    have top : evenLaw H (K-1) ((K-1)^2) := by simpa [w,K] using atom H w
    have a := mix z o (L/2) (by linarith) (by linarith)
    let t := (K-L)/(K-1); have tlo : 0≤t := div_nonneg (by linarith) kp.le
    have one : 1≤L := by apply (le_div_iff₀ kp).2; linarith
    have thi : t≤1 := (div_le_iff₀ kp).2 (by linarith)
    have b := mix z top t tlo thi; have eq : t*(K-1)=K-L := div_mul_cancel₀ _ kp.ne'
    refine ⟨2*L,by convert a using 1 <;> ring,?_⟩
    convert b using 1 <;> nlinarith only [eq,id,show t*(K-1)^2=(K-L)*(K-1) by rw [←eq]; ring]
  constructor
  · intro v; exact ⟨lower v,by linarith [lower (reflect v)]⟩
  · rintro ⟨lo,hi⟩; have endp := reflect corner
    obtain ⟨s,p,q⟩ := corner; obtain ⟨v,p',q'⟩ := endp
    have room : 0<K-L-L := by linarith
    let t := (m-L)/(K-L-L); have low : 0≤t := div_nonneg (by linarith) room.le
    have high : t≤1 := (div_le_iff₀ room).2 (by linarith)
    have eq : t*(K-L-L)=m-L := div_mul_cancel₀ _ room.ne'
    have mid : (1-t)*L+t*(K-L)=m := by linarith only [eq]
    refine ⟨(1-t)*s+t*v,mid ▸ (mix p p' t low high),?_⟩
    have joined := mix q q' t low high
    convert joined using 1 <;> rw [←mid] <;> ring

end MathlibExt.Probability.ParityFlatClockMeanRange
