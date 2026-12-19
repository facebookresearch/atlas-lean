/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Potentials for additive walk rewards

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the walk transition matrix, pp. 35–36. Vadhan describes walks on
directed graphs. The endpoint-reward characterization and stationary centering consequence are
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ClosedWalkRewardPotentials
open Finset
variable {I : Type*}

/-- **Realized walk and accumulated reward.** A zero-step walk stays put and earns zero.
Appending an allowed directed edge earns its prescribed real value. Several walks may have
the same endpoints but different rewards unless the closed-walk condition below holds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the walk transition matrix, pp. 35–36. Vadhan considers walks in
directed graphs. This relation additionally records an additive real observable. -/
inductive Journey (E : I → I → Prop) (w : I → I → ℝ) (i : I) : I → ℝ → Prop
  | idle : Journey E w i i 0
  | step {j k a} : Journey E w i j a → E j k → Journey E w i k (a+w j k)

private lemma join {E : I → I → Prop} {w : I → I → ℝ} {i j k : I} {a b : ℝ}
    (p : Journey E w i j a) (q : Journey E w j k b) : Journey E w i k (a+b) := by
  induction q with
  | idle => simpa using p
  | step pre e ih => rw [← add_assoc]; exact ih.step e

private lemma telescopes {E : I → I → Prop} {w : I → I → ℝ} {u : I → ℝ}
    (edge : ∀ i j, E i j → w i j = u j - u i) {i j a} (p : Journey E w i j a) : a=u j-u i := by
  induction p with
  | idle => ring
  | step _ h ih => rw [ih,edge _ _ h]; ring

/-- **Closed rewards detect state potentials.** Fix a starting state. Assume every state
can be reached from it and can return to it. All closed walks at the start have reward zero
iff there is a unique potential vanishing there whose difference gives the reward on every
allowed edge. In that case every path's reward is fixed by its endpoints; testing loops
based at one starting state suffices. No finiteness or stochastic assumptions are needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the walk transition matrix, pp. 35–36. The book models graph walks by
edge sequences. The potential representation and normalization at a root are derived here. -/
theorem characterize (E : I → I → Prop) (w : I → I → ℝ) (o : I)
    (out : ∀ i, ∃ a, Journey E w o i a) (back : ∀ i, ∃ b, Journey E w i o b) :
    (∀ a, Journey E w o o a → a=0) ↔ ∃! u : I → ℝ, u o=0 ∧ ∀ i j, E i j → w i j = u j - u i := by
  constructor
  · intro zero; choose u path using out
    have unique (i a b) (p : Journey E w o i a) (q : Journey E w o i b) : a=b := by
      obtain ⟨c,ret⟩ := back i
      have x := zero _ (join p ret); have y := zero _ (join q ret); linarith
    have base := zero _ (path o)
    refine ⟨u,⟨base,?_⟩,?_⟩
    · intro i j e; have eq := unique j _ _ ((path i).step e) (path j); linarith
    · intro v h; funext i; have eq := telescopes h.2 (path i); rw [h.1] at eq; linarith
  · rintro ⟨u,h,_⟩ a p; have eq := telescopes h.2 p; linarith

/-- **Stationary edge flows center a potential reward.** Let a finite directed edge flow
vanish outside the allowed edges and carry equal incoming and outgoing mass at each state.
The flow-weighted sum of any potential difference is zero. For a stationary walk use its
stationary edge probabilities; no reversibility assumption is necessary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the walk transition matrix, pp. 35–36. Vadhan describes finite row
evolution. This zero-drift consequence of balanced flow is derived here. -/
theorem center [Fintype I] (E : I → I → Prop) (w q : I → I → ℝ) (u : I → ℝ)
    (ok : ∀ i j, E i j → w i j = u j - u i) (support : ∀ i j, ¬E i j → q i j = 0)
    (bal : ∀ i, (∑ j, q i j) = ∑ j, q j i) : (∑ i, ∑ j,q i j*w i j)=0 := by
  have e i j : q i j*w i j=q i j*u j-q i j*u i := by
    by_cases h : E i j
    · rw [ok _ _ h]; ring
    · rw [support _ _ h]; ring
  simp_rw [e,sum_sub_distrib,← sum_mul,bal]; rw [sum_comm]; simp_rw [← sum_mul]; ring

end MathlibExt.Probability.ClosedWalkRewardPotentials
