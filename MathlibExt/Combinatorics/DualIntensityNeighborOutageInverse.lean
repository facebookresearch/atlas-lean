/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Overlapping neighborhoods under random right-vertex deletion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, neighborhoods of bipartite graphs, pp. 81–83. Vadhan describes bipartite neighborhoods and
their expansion. The two-intensity inverse from outage covariances is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DualIntensityNeighborOutageInverse
open Finset

/-- **Covariance of two neighborhood outages.** Right vertices fail independently
with probability $t$. Both left vertices lose all neighbors when their entire union fails;
the product of their individual outage probabilities counts the intersection twice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, neighborhoods of bipartite graphs, pp. 81–83. Vadhan considers neighborhood sets in
bipartite graphs. The dropout experiment and covariance readout are defined here. -/
def gap (t : ℝ) (u k : ℕ) := t^u-t^(u+k)

/-- **Two outage levels recover union and overlap sizes.** Observe only the excess
joint isolation probability at failure rates $t$ and $t^2$, where $0<t<1$. Positive readings
identify the union and intersection cardinalities separately, without knowing either degree.
Two disjoint pairs always have the same zero readings. One intensity alone can confuse even
identical singleton neighborhoods with identical two-element neighborhoods at an interior rate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, neighborhoods of bipartite graphs, pp. 81–83. Vadhan studies sets of neighbors and their
sizes. The two-intensity inverse and one-intensity ambiguity are proved here. -/
theorem identify {I : Type*} [DecidableEq I] (A B : Finset I) (t : ℝ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let u := (A∪B).card; let k := (A∩B).card
    gap t u k=t^u-t^A.card*t^B.card ∧
      (∀ v l,(gap t u k=gap t v l ∧ gap (t^2) u k=gap (t^2) v l) ↔
        (k=0 ∧ l=0) ∨ (u=v ∧ k=l)) ∧
      ∃ s : ℝ,s∈Set.Ioo (0:ℝ) 1 ∧ gap s 1 1=gap s 2 2 := by
  intro u k
  have pair (a b : ℕ) : gap (t^2) a b=gap t a b*(t^a+t^(a+b)) := by
    have h j : (t^2)^j=(t^j)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    dsimp [gap]; rw [h,h]; ring
  have zero a b : gap t a b=0 ↔ b=0 := by
    dsimp [gap]; rw [sub_eq_zero,(pow_right_injective₀ ht.1 ht.2.ne).eq_iff]; omega
  refine ⟨?_,?_,?_⟩
  · rw [← pow_add]; dsimp [gap,u,k]; rw [card_union_add_card_inter]
  · intro v l; constructor
    · rintro ⟨one,two⟩; by_cases e : k=0
      · exact Or.inl ⟨e,(zero v l).mp (one ▸ (zero u k).mpr e)⟩
      · right; rw [pair,pair,← one] at two
        have sum := mul_left_cancel₀ (fun z ↦ e ((zero u k).mp z)) two
        dsimp [gap] at one; have left := (pow_right_injective₀ ht.1 ht.2.ne)
          (show t^u=t^v by linarith only [one,sum])
        have right := (pow_right_injective₀ ht.1 ht.2.ne)
          (show t^(u+k)=t^(v+l) by linarith only [one,sum])
        exact ⟨left,by omega⟩
    · rintro (⟨hk,hl⟩|⟨rfl,rfl⟩) <;> simp_all [gap]
  · let s := (Real.sqrt 5-1)/2; have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have pos := Real.sqrt_nonneg 5
    have val : s^2+s=1 := by dsimp [s]; nlinarith only [sq]
    refine ⟨s,⟨by dsimp [s]; nlinarith,by dsimp [s]; nlinarith⟩,?_⟩
    dsimp [gap]; linear_combination (s^2-s)*val

end MathlibExt.Combinatorics.DualIntensityNeighborOutageInverse
