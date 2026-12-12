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
# Ordered independent sources observed through a tagged maximum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite samples, pp. 24–25. Vadhan uses independent finite observations. The
priority maximum experiment and the descending joint recovery are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PriorityMaximumTaggedSourceInverse

/-- **Winner-tag masses at one ordered level.** The inputs $a,b$ are the two
cumulative masses through this level and $u,v$ are those just below. The first source
wins ties. Hence a first-source win uses the second CDF through the level whereas a
second-source win uses the first CDF strictly below it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite samples, pp. 24–25. Vadhan considers independent finite draws. This
asymmetric score-and-tag readout is defined here. -/
def tags (u v a b : ℝ) := ((a-u)*b,(b-v)*u)

/-- **Positive lower tails permit descending reconstruction of both source laws.**
At each level one knows the two raw winner-tag masses, not the losing score. Starting
from the two terminal CDF values one, all lower CDFs are identified as long as the bottom
atoms are positive. At the lowest score the first tag alone is possible. Two sources with
different lower tails can give identical tagged maxima without this positivity assumption.
CDF differences, not just strictly increasing CDFs, are allowed to be zero above the bottom.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite samples, pp. 24–25. Vadhan uses independent observations. The priority
tie convention, inverse recurrence and missing-support ambiguity are proved here. -/
theorem inverse (n : ℕ) (F G H K : ℕ → ℝ) (f : F n = 1) (g : G n = 1)
    (h : H n = 1) (k : K n = 1) (fp : ∀ j, j ≤ n → 0 < F j) (gp : ∀ j, j ≤ n → 0 < G j) :
    let obs := fun (A B : ℕ → ℝ) j ↦ tags (A j) (B j) (A (j+1)) (B (j+1))
    ((∀ j,j < n → obs F G j=obs H K j) ↔ ∀ j,j ≤ n → F j=H j ∧ G j=K j) ∧
      (∀ j,j < n → let z := obs F G j
        F j=F (j+1)-z.1/G (j+1) ∧ G j=G (j+1)-z.2/F j) ∧
      (∃ u v a b : ℝ,u∈Set.Icc (0:ℝ) 1 ∧ v∈Set.Icc (0:ℝ) 1 ∧ a∈Set.Icc (0:ℝ) 1 ∧ b∈Set.Icc (0:ℝ) 1 ∧
        (u≠a ∨ v≠b) ∧ u*v=a*b ∧ tags u v 1 1=tags a b 1 1) := by
  intro obs
  have step j (le : j < n) (same : obs F G j=obs H K j)
      (A : F (j+1)=H (j+1)) (B : G (j+1)=K (j+1)) : F j=H j ∧ G j=K j := by
    have p := congrArg Prod.fst same; have q := congrArg Prod.snd same
    change (F (j+1)-F j)*G (j+1)=(H (j+1)-H j)*K (j+1) at p
    change (G (j+1)-G j)*F j=(K (j+1)-K j)*H j at q
    rw [← A,← B] at p; have fst : F j=H j := by
      have eq := mul_right_cancel₀ (gp _ le).ne' p; linarith only [eq]
    rw [← B,← fst] at q; have eq := mul_right_cancel₀ (fp _ le.le).ne' q
    exact ⟨fst,by linarith only [eq]⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro same j cap; have down m (le : m ≤ n) : F (n-m)=H (n-m) ∧ G (n-m)=K (n-m) := by
      induction m with
      | zero => simpa using And.intro (f.trans h.symm) (g.trans k.symm)
      | succ m ih => let t := n-(m+1); have lt : t < n := by dsimp [t]; omega
                     have eq : t+1=n-m := by dsimp [t]; omega
                     have v := ih (by omega); exact step t lt (same t lt) (eq ▸ v.1) (eq ▸ v.2)
    simpa [Nat.sub_sub_self cap] using down (n-j) (Nat.sub_le ..)
  · intro same j le; obtain ⟨a,b⟩ := same j le.le; obtain ⟨c,d⟩ := same (j+1) le
    dsimp [obs]; rw [a,b,c,d]
  · intro j le; dsimp [obs,tags]
    rw [mul_div_cancel_right₀ _ (gp _ le).ne',mul_div_cancel_right₀ _ (fp _ le.le).ne']
    constructor <;> ring
  · exact ⟨0,1/4,0,1/2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      by norm_num [tags]⟩

end MathlibExt.Probability.PriorityMaximumTaggedSourceInverse
