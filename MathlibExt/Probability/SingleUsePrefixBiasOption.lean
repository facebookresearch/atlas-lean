/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A single optional bias in a prefix tree

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent and prefix-dependent bit probabilities, pp. 170–171. Vadhan bounds conditional
bit biases and contrasts them with independence. The intervention rule and gain recursion are
defined here; optimality of the recursion and the strict timing example are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleUsePrefixBiasOption

/-- **Fair binary payoff tree.** A leaf pays a real value and an internal node
reads a bit, taking the left or right child according to its value. Different paths may
terminate at different depths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent and prefix-dependent bit probabilities, pp. 170–171. Vadhan studies
prefix-conditioned bit probabilities. The payoff tree will have a one-use bias budget. -/
inductive Tree where
  | leaf (x : ℝ)
  | fork (l r : Tree)

/-- **Fair continuation payoff.** After the only bias token is spent, every fresh
bit is fair; average the two child payoffs at each remaining node.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent and prefix-dependent bit probabilities, pp. 170–171. Vadhan discusses
independent and prefix-dependent bit sources. This is the fair baseline. -/
noncomputable def fair : Tree → ℝ
  | .leaf x => x
  | .fork l r => (fair l+fair r)/2

/-- **Admissible scores with at most one bias intervention per realized path.**
At a node a policy can spend immediately and take fair continuations, or take a fair step
and let each child choose its own policy. The two child policies may differ: only one
child is reached. A positive shift favors the right child; its magnitude is bounded by $e$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent and prefix-dependent bit probabilities, pp. 170–171. Vadhan lets the next bit
depend on its prefix. The option to intervene once per realized path is defined here. -/
def attainable (e : ℝ) : Tree → Set ℝ
  | .leaf x => {x}
  | .fork l r => {x | (∃ u,|u| ≤ e ∧ x=(fair l+fair r)/2+u*(fair r-fair l)) ∨
      ∃ a ∈ attainable e l,∃ b ∈ attainable e r,x=(a+b)/2}

/-- **Gain of the best time to spend one token.** Immediate spending gains the bias
radius times the absolute difference between fair child payoffs. Deferring yields the
average of the child gains; use the larger of these values. A leaf has no further gain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent and prefix-dependent bit probabilities, pp. 170–171. Vadhan considers
adaptive bit biases. The stopping recursion for one bias intervention is defined here. -/
noncomputable def bonus (e : ℝ) : Tree → ℝ
  | .leaf _ => 0
  | .fork l r => max (e*|fair r-fair l|) ((bonus e l+bonus e r)/2)

/-- **Gain when the intervention depth is chosen before seeing any bits.** The
bias direction can still depend on the realized prefix, but spending is permitted only
at the designated depth. Branches terminating before then receive no improvement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent and prefix-dependent bit probabilities, pp. 170–171. Vadhan contrasts
independent and history-dependent bits. This depth comparison isolates the value of timing. -/
noncomputable def fixedGain (e : ℝ) (T : Tree) (d : ℕ) : ℝ :=
  match T,d with
  | .leaf _,_ => 0
  | .fork l r,0 => e*|fair r-fair l|
  | .fork l r,d+1 => (fixedGain e l d+fixedGain e r d)/2

/-- **Adaptive timing attains the stopping value and can beat every fixed depth.**
Use a symmetric interval around one half of positive radius at most one half. In a finite
payoff tree the fair baseline plus the stated bonus is the greatest admissible expected
score, with an attaining policy. A depth-three binary payoff that reads the second bit on
the left and the third bit on the right gains the entire radius with adaptive timing, but
at most half the radius at any prechosen depth even when its direction can depend on the prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, independent and prefix-dependent bit probabilities, pp. 170–171. Vadhan describes weak
bit sources with bounded conditional probabilities. The one-token optimum and the strict timing
example are proved here. -/
theorem optimum (e : ℝ) (he : e ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (∀ T,IsGreatest (attainable e T) (fair T+bonus e T)) ∧
      (let bit := Tree.fork (.leaf 0) (.leaf 1); let delay := Tree.fork bit bit
       let T := Tree.fork bit delay
       bonus e T=e ∧ (∀ d,fixedGain e T d ≤ e/2) ∧ fixedGain e T 1=e/2) := by
  have ge := he.1.le
  constructor
  · intro T; induction T with
    | leaf x => simp [fair,bonus,attainable,IsGreatest]
    | fork l r il ir =>
      let m := (fair l+fair r)/2; let c := fair r-fair l
      have immediate : m+e*|c|∈attainable e (.fork l r) := by
        left; by_cases p : 0 ≤ c
        · exact ⟨e,by simp [abs_of_nonneg ge],by rw [abs_of_nonneg p]⟩
        · refine ⟨-e,by simp [abs_of_nonneg ge],?_⟩; change m+e*|c|=m+-e*c
          rw [abs_of_nonpos (le_of_not_ge p)]; ring
      have defer : m+(bonus e l+bonus e r)/2∈attainable e (.fork l r) := by
        right; exact ⟨_,il.1,_,ir.1,by dsimp [m]; ring⟩
      change IsGreatest _ (m+max (e*|c|) ((bonus e l+bonus e r)/2))
      constructor
      · rcases le_total (e*|c|) ((bonus e l+bonus e r)/2) with h|h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      · intro x hx; rcases hx with ⟨u,hu,rfl⟩|⟨a,ha,b,hb,rfl⟩
        · have bound : u*c ≤ e*|c| := calc
            u*c ≤ |u*c| := le_abs_self _
            _ = |u| * |c| := abs_mul ..
            _ ≤ e*|c| := mul_le_mul_of_nonneg_right hu (abs_nonneg c)
          change m+u*c ≤ m+_
          exact add_le_add_right (bound.trans (le_max_left ..)) m
        · have a' := il.2 ha; have b' := ir.2 hb
          have best := le_max_right (e*|c|) ((bonus e l+bonus e r)/2)
          dsimp [m] at *; linarith
  · intro bit delay T
    have bitS d : fixedGain e bit (d+1)=0 := by simp [bit,fixedGain]
    have dl d : fixedGain e delay (d+1)=fixedGain e bit d := by dsimp [delay,fixedGain]; ring
    refine ⟨?_,?_,?_⟩
    · norm_num [T,bit,delay,fair,bonus,abs_of_nonneg ge,ge,max_def]
    · intro d; cases d with
      | zero => norm_num [T,delay,bit,fixedGain,fair]; linarith
      | succ d => change (fixedGain e bit d+fixedGain e delay d)/2 ≤ e/2
                  cases d with
                  | zero => norm_num [delay,bit,fixedGain,fair]
                  | succ d => rw [bitS,dl]; cases d <;> simp [bit,fixedGain,fair]; linarith
    · norm_num [T,delay,bit,fixedGain,fair]

end MathlibExt.Probability.SingleUsePrefixBiasOption
