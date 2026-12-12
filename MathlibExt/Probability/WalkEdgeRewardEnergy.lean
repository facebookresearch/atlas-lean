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
# Variance of path-dependent walk rewards

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.4, Lemma 3.27, p. 68. Vadhan describes
transition rows and uses variance to control sampling. The finite-horizon edge-reward innovation
and zero-risk certificate are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.WalkEdgeRewardEnergy
open Finset
variable {I : Type*} [Fintype I]

/-- **First and second reward moments.** From a finite state, take the indicated number
of steps. Add each traversed edge's reward and the payoff of the last state. The stage index
counts down, allowing time-dependent transitions and rewards. This pair computes the mean
and the raw second moment under stochastic transition rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.4, Lemma 3.27, p. 68. The source gives the
row action for walks. These recursions include random accumulated edge rewards. -/
noncomputable def moments (P r : ℕ → I → I → ℝ) (g : I → ℝ) : ℕ → I → ℝ × ℝ
  | 0,i => (g i,(g i)^2)
  | n+1,i => (∑ j,P n i j*(r n i j+(moments P r g n j).1),
      ∑ j,P n i j*((r n i j)^2+2*r n i j*(moments P r g n j).1+(moments P r g n j).2))

/-- **Expected innovation energy.** Each successor contributes its squared departure
from the current conditional mean, plus its remaining innovation energy. All terms carry
their transition weights. At zero steps the terminal state is already known.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.4, Lemma 3.27, p. 68. Vadhan uses variance
in a sampling bound. This edge-by-edge propagation of conditional prediction errors is derived
for finite walks. -/
noncomputable def energy (P r : ℕ → I → I → ℝ) (g : I → ℝ) : ℕ → I → ℝ
  | 0,_ => 0
  | n+1,i => ∑ j,P n i j*((r n i j+(moments P r g n j).1-(moments P r g (n+1) i).1)^2+
      energy P r g n j)

/-- **Exact variance and zero-risk transitions.** For finite states, nonnegative rows
of sum one and arbitrary real payoffs, the variance of total reward equals the accumulated
innovation energy. At a positive horizon this is zero iff every positive-probability next
state predicts the same total as the current mean and has no residual reward uncertainty.
Zero-probability successors impose neither condition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.4, Lemma 3.27, p. 68. The textbook gives
finite walk evolution and a variance-based tail bound. The exact finite reward decomposition and
degeneracy criterion are derived here. -/
theorem account (P r : ℕ → I → I → ℝ) (g : I → ℝ) (pos : ∀ n i j, 0 ≤ P n i j)
    (norm : ∀ n i, (∑ j, P n i j) = 1) :
    (∀ n i,(moments P r g n i).2-(moments P r g n i).1^2=energy P r g n i) ∧
      ∀ n i,energy P r g (n+1) i=0 ↔ ∀ j,0<P n i j →
        r n i j+(moments P r g n j).1=(moments P r g (n+1) i).1 ∧ energy P r g n j=0 := by
  have nn n i : 0 ≤ energy P r g n i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      exact sum_nonneg fun j _ ↦ mul_nonneg (pos n i j) (add_nonneg (sq_nonneg _) (ih j))
  constructor
  · intro n i; induction n generalizing i with
    | zero => simp [moments,energy]
    | succ n ih =>
      let m := (moments P r g (n+1) i).1
      have avg : (∑ j,P n i j*(r n i j+(moments P r g n j).1))=m := rfl
      have term j : P n i j*((r n i j+(moments P r g n j).1-m)^2+energy P r g n j)=
          P n i j*((r n i j)^2+2*r n i j*(moments P r g n j).1+(moments P r g n j).2)-
          (P n i j*(r n i j+(moments P r g n j).1))*(2*m)+P n i j*m^2 := by rw [← ih]; ring
      change _ - m^2=∑ j,P n i j*((r n i j+(moments P r g n j).1-m)^2+energy P r g n j)
      simp_rw [term,sum_add_distrib,sum_sub_distrib,← sum_mul,avg,norm]
      change (∑ j,P n i j*((r n i j)^2+2*r n i j*(moments P r g n j).1+(moments P r g n j).2))-m^2=_
      ring
  · intro n i; simp only [energy]; constructor
    · intro h j hj
      have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (pos n i j)
        (add_nonneg (sq_nonneg _) (nn n j)))).mp h j (mem_univ _)
      have e := (mul_eq_zero.mp z).resolve_left hj.ne'
      constructor <;> nlinarith [nn n j,
        sq_nonneg (r n i j+(moments P r g n j).1-(moments P r g (n+1) i).1)]
    · intro h; apply sum_eq_zero; intro j _; by_cases e : P n i j=0
      · simp [e]
      · obtain ⟨a,b⟩ := h j (lt_of_le_of_ne (pos n i j) (Ne.symm e)); rw [a,b]; ring

end MathlibExt.Probability.WalkEdgeRewardEnergy
