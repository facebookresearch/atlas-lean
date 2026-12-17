/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem checkCount (n k : ℕ) :
    (∑ i∈range n,if i<k then (1:ℝ) else 0)=(min n k:ℕ) := by
  induction n with
  | zero => simp
  | succ n h => rw [sum_range_succ,h]; split_ifs with lt
                · rw [min_eq_left (by omega),min_eq_left (by omega)]; push_cast; ring
                · rw [min_eq_right (by omega),min_eq_right (by omega),add_zero]

/-- **Opposite enhanced checks minimize every random-phase waiting tail.**
In each period of $N\ge5$ independent checks all failure probabilities are $q\in(0,1)$
except at two slots a distance $d$ apart, where the failure factors are multiplied by
$a,b\in(0,1)$. With a uniform starting phase, the offsets to these slots can be written
$i,(i+d)\bmod N$ for uniform $0\le i<N$. Waiting-time survival at every horizon is
smallest when the two cyclic gaps differ by at most one. These and only these designs
minimize all tails. In fact one half-period survival reading distinguishes every
spacing up to reflection, not just the optimal designs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, gives independent signs with unequal biases. The
random-phase comparison for two enhanced tests in a periodic schedule is proved here. -/
theorem two_phase_inspection_spacing (N : ℕ) (pN : 5 ≤ N) (q a b : ℝ)
    (pq : q ∈ Set.Ioo 0 1) (pa : a ∈ Set.Ioo 0 1) (pb : b ∈ Set.Ioo 0 1) :
    let localTail := fun d k : ℕ => (∑ i∈range N,
      (if i<k then a else 1)*(if (i+d)%N<k then b else 1))/(N:ℝ)
    let F := fun d t : ℕ => q^t*(a*b)^(t/N)*localTail d (t%N)
    let C := fun d k : ℕ => (k-d)+(k-(N-d))
    let m := N/2
    ∀ d, 0<d → d<N → (∀ k≤N,(N:ℝ)*localTail d k=
      N-(k:ℝ)*((1-a)+(1-b))+(C d k:ℝ)*(1-a)*(1-b)) ∧
      (∀ t,F m t≤F d t) ∧ (F m m=F d m ↔ d=m ∨ d=N-m) ∧
      ∀ e,0<e → e<N → (F d m=F e m ↔ d=e ∨ d=N-e) := by
  intro localTail F C m d pd dN
  have npos : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have analyze s (sN : s<N) k (kn : k≤N) : (N:ℝ)*localTail s k=
      N-(k:ℝ)*((1-a)+(1-b))+(C s k:ℝ)*(1-a)*(1-b) := by
    let I := fun j : ℕ => if j<k then (1:ℝ) else 0
    let J := fun i : ℕ => I ((i+s)%N)
    have cnt : (∑ i∈range N,I i)=(k:ℝ) := by rw [checkCount,min_eq_right kn]
    have hleft i (hi : i<N-s) : J i=(if i<k-s then 1 else 0) := by
      dsimp only [J,I]; rw [Nat.mod_eq_of_lt (show i+s<N by omega)]
      simp only [show i+s<k ↔ i<k-s by omega]
    have hright i (hi : i<s) : J (N-s+i)=I i := by
      dsimp only [J]; rw [show N-s+i+s=i+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have split (f : ℕ → ℝ) : (∑ i∈range N,f i)=
        (∑ i∈range (N-s),f i)+∑ i∈range s,f (N-s+i) := by
      simpa only [Nat.sub_add_cancel sN.le] using sum_range_add f (N-s) s
    have cj : (∑ i∈range N,J i)=(k:ℝ) := by
      rw [split]; rw [sum_congr rfl (fun i hi => hleft i (mem_range.mp hi)),
        sum_congr rfl (fun i hi => hright i (mem_range.mp hi)),checkCount,checkCount]
      exact_mod_cast (by omega : min (N-s) (k-s)+min s k=k)
    have both : (∑ i∈range N,I i*J i)=(C s k:ℝ) := by
      rw [split]; have f i (hi : i∈range (N-s)) : I i*J i=(if i<k-s then 1 else 0) := by
        rw [hleft i (mem_range.mp hi)]; dsimp only [I]; split_ifs <;> norm_num; omega
      have g i (hi : i∈range s) : I (N-s+i)*J (N-s+i)=(if i<k-(N-s) then 1 else 0) := by
        rw [hright i (mem_range.mp hi)]; dsimp only [I]; split_ifs <;> norm_num <;> omega
      rw [sum_congr rfl f,sum_congr rfl g,checkCount,checkCount]; dsimp only [C]
      exact_mod_cast (by omega : min (N-s) (k-s)+min s (k-(N-s))=(k-s)+(k-(N-s)))
    have cell i : (if i<k then a else 1)*(if (i+s)%N<k then b else 1)=
        1-I i*(1-a)-J i*(1-b)+(I i*J i)*((1-a)*(1-b)) := by
      dsimp only [I,J]; split_ifs <;> ring
    dsimp only [localTail]; rw [mul_div_cancel₀ _ npos.ne']
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,←sum_mul,cnt,cj,both,sum_const,card_range,
      nsmul_eq_mul,mul_one]; ring
  have mN : m<N := by dsimp only [m]; omega
  have mC k : C m k≤C d k := by dsimp only [C,m]; omega
  have eC : C m m=C d m ↔ d=m ∨ d=N-m := by dsimp only [C,m]; omega
  have gain t : 0<q^t*(a*b)^(t/N) := mul_pos (pow_pos pq.1 _) (pow_pos (mul_pos pa.1 pb.1) _)
  have extra := mul_pos (sub_pos.mpr pa.2) (sub_pos.mpr pb.2)
  refine ⟨analyze d dN,?_,?_,?_⟩
  · intro t; apply mul_le_mul_of_nonneg_left _ (gain t).le; apply le_of_mul_le_mul_left _ npos
    rw [analyze m mN _ (Nat.mod_lt _ (by omega)).le,analyze d dN _ (Nat.mod_lt _ (by omega)).le]
    have v : (C m (t%N):ℝ)≤C d (t%N) := by exact_mod_cast mC (t%N)
    linarith only [mul_le_mul_of_nonneg_right v extra.le]
  · dsimp only [F]; rw [mul_right_inj' (gain m).ne',Nat.mod_eq_of_lt mN,←mul_right_inj' npos.ne',
      analyze m mN m mN.le,analyze d dN m mN.le,add_right_inj,mul_left_inj' (sub_pos.mpr pb.2).ne',
      mul_left_inj' (sub_pos.mpr pa.2).ne',Nat.cast_inj,eC]
  · intro e pe en; dsimp only [F]
    rw [mul_right_inj' (gain m).ne',Nat.mod_eq_of_lt mN,←mul_right_inj' npos.ne',
      analyze d dN m mN.le,analyze e en m mN.le,add_right_inj,mul_left_inj' (sub_pos.mpr pb.2).ne',
      mul_left_inj' (sub_pos.mpr pa.2).ne',Nat.cast_inj]; dsimp only [C,m]; omega

end MathlibExt.Probability
