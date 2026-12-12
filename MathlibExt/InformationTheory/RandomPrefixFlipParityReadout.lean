/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Word readouts after repeated random prefix complements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary indexed words and disagreements, pp. 132–134; §2.3.1, independent samples, p. 24.
Vadhan discusses relative coordinate disagreement and independent sampling. The prefix-flip
observation and its even and odd inversions are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RandomPrefixFlipParityReadout
open Finset

/-- **Expected signed total after independent uniform prefix flips.** On $2m$
positions put the $j$-th pair at the two sites symmetric about the middle, numbered from
the center outwards starting at zero. A coordinate is negated precisely when the sampled
prefix includes it. The two expected one-step multipliers are opposite and their shared
magnitude is $(2j+1)/(2m+1)$. The empty and full prefixes each have the same probability
as every intermediate prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary indexed words and disagreements, pp. 132–134; §2.3.1, independent samples, p. 24.
Vadhan compares symbols at indexed sites. The random prefix operation and signed readout are
defined here. -/
noncomputable def total {m : ℕ} (L R : Fin m → ℝ) (r : ℕ) :=
  ∑ j,let a := (2*(j.val:ℝ)+1)/(2*m+1); L j*(-a)^r+R j*a^r

/-- **One uniform prefix gives an explicit signed multiplier at each site.**
At zero-based position $i<n$, prefix lengths from zero through $i$ leave the score alone;
the remaining lengths negate it. Average over all $n+1$ prefix lengths with equal weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary indexed words and disagreements, pp. 132–134; §2.3.1, independent samples, p. 24.
Vadhan studies sampling over a finite domain. The multiplier for the prefix operation is
calculated here. -/
theorem oneStep (n i : ℕ) (lt : i < n) (v : ℝ) :
    (∑ k ∈ range (n+1),if k ≤ i then v else -v)/(n+1)=((2*(i:ℝ)+1-n)/(n+1))*v := by
  have cnt : (range (n+1)).filter (fun k ↦ k ≤ i)=range (i+1) := by ext k; simp; omega
  have cell (k : ℕ) : (if k ≤ i then v else -v)=(if k ≤ i then 2*v else 0)-v := by
    split_ifs <;> ring
  simp_rw [cell,sum_sub_distrib]; rw [← sum_filter,cnt]
  simp only [sum_const,card_range,nsmul_eq_mul]
  push_cast; ring

/-- **Even and odd observation times identify complementary pair data.** On
an even-length word, the first $m$ readings of either parity determine precisely the sums
or the oriented differences on its $m$ reflected pairs. Taken together they identify every
signed coordinate. For binary signs a pair sum determines only the unordered pair; thus
independent swaps within reflected pairs are exactly the ambiguity in the even readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary indexed words and disagreements, pp. 132–134; §2.3.1, independent samples, p. 24.
Vadhan uses independent observations and indexed binary words. The split of this readout by time
parity and the finite inversion are proved here. -/
theorem classify {m : ℕ} (L R U V : Fin m → ℝ) :
    ((∀ r : Fin m,total L R (2*r.val)=total U V (2*r.val)) ↔ ∀ j,L j+R j=U j+V j) ∧
      ((∀ r : Fin m,total L R (2*r.val+1)=total U V (2*r.val+1)) ↔ ∀ j,R j-L j=V j-U j) ∧
      ((∀ r : ℕ,r < 2*m → total L R r=total U V r) ↔ L=U ∧ R=V) ∧
      (∀ a b c d : Bool,(if a then (1:ℝ) else -1)+(if b then 1 else -1)=
        (if c then 1 else -1)+(if d then 1 else -1) ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c)) := by
  classical
  let A := fun j : Fin m ↦ (2*(j.val:ℝ)+1)/(2*m+1); let B := fun j ↦ (A j)^2
  have den : (0:ℝ) < 2*m+1 := by positivity
  have pos j : 0 < A j := by dsimp [A]; positivity
  have inj : Function.Injective B := by
    intro i j eq; have h : A i=A j := by dsimp [B] at eq; nlinarith only [eq,pos i,pos j]
    apply Fin.ext; dsimp [A] at h
    have e := (div_left_inj₀ den.ne').mp h; exact_mod_cast (by linarith : (i.val:ℝ)=j.val)
  have E (x y : Fin m → ℝ) r : total x y (2*r)=∑ j,(x j+y j)*B j^r := by
    dsimp only [total,B,A]; apply sum_congr rfl; intro j _; rw [pow_mul,pow_mul]; ring
  have O (x y : Fin m → ℝ) r : total x y (2*r+1)=∑ j,((y j-x j)*A j)*B j^r := by
    dsimp only [total,B,A]; apply sum_congr rfl; intro j _
    rw [pow_succ,pow_succ,pow_mul,pow_mul]; ring
  have inv (a b : Fin m → ℝ) :
      (∀ r : Fin m,(∑ j,a j*B j^r.val)=∑ j,b j*B j^r.val) ↔ ∀ j,a j=b j := by
    constructor
    · intro obs; have moment (r : Fin m) : (∑ j,(a j-b j)*B j^r.val)=0 := by
        simp_rw [sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr (obs r)
      have e := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj (v := fun j ↦ a j-b j) moment
      intro j; have v := congrFun e j; exact sub_eq_zero.mp v
    · intro h r; exact sum_congr rfl (fun j _ ↦ by rw [h])
  have even : (∀ r : Fin m,total L R (2*r.val)=total U V (2*r.val)) ↔ ∀ j,L j+R j=U j+V j := by
    simp only [E]; exact inv _ _
  have odd : (∀ r : Fin m,total L R (2*r.val+1)=total U V (2*r.val+1)) ↔ ∀ j,R j-L j=V j-U j := by
    simp only [O]; rw [inv]; exact forall_congr' (fun j ↦ mul_left_inj' (pos j).ne')
  refine ⟨even,odd,⟨?_,?_⟩,?_⟩
  · intro all; have a := even.mp (fun r ↦ all _ (by have := r.isLt; omega))
    have b := odd.mp (fun r ↦ all _ (by have := r.isLt; omega))
    exact ⟨funext (fun j ↦ by linarith only [a j,b j]),funext (fun j ↦ by linarith only [a j,b j])⟩
  · rintro ⟨rfl,rfl⟩; simp
  · intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> norm_num

end MathlibExt.InformationTheory.RandomPrefixFlipParityReadout
