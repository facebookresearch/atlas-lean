/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Expected improvement from a last cut decision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan analyzes a uniformly random cut.
Optimizing one final incident cut and classifying when the gain reaches its lower bound are
derived here, rather than a deterministic boundary elimination.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.LastVertexCutGain
open Finset
variable {I : Type*} [Fintype I]

/-- **Signed load of the remaining neighbors.** In a weighted star, code each
neighbor's side by a sign; `rest w c` is the sum of the weights $w_i$ with sign $+$ when
$c_i$ is true and $-$ otherwise. Read as a cut, it is the difference between the incident
weights on the two sides of the center; no declaration here states that link.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan outputs a uniformly random vertex subset
as a cut. Here one neighbor is distinguished and all other signs are summarized in this load. -/
def rest (w : I → ℝ) (c : I → Bool) := ∑ i,if c i then w i else -w i

/-- **Batched last-center gain given the other neighbors.** With all other signs
fixed at signed load $r$, average over the two signs of a distinguished neighbor of
weight $a$. For each choice the better center improves over an independent fair center
by half the absolute signed load. This function already includes the two averaging factors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. The source's random cut does not optimize its
last vertex. This conditional comparison is derived for a single weighted incident star. -/
noncomputable def gain (a r : ℝ) := (|a+r|+|r-a|)/4

/-- **Optimizing the last cut choice realizes the conditional gain.** Suppose the
already colored neighbors carry total edge weights $u,v$ on the two sides. Average the
best center choice over both possible sides of the remaining neighbor of weight $a$.
Subtracting the independent-center benchmark gives the gain at signed load $u-v$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. The random-cut model motivates the comparison;
this exact conditional maximization is derived here. -/
theorem conditional (u v a : ℝ) :
    (max (u+a) v+max u (v+a))/2-(u+v+a)/2=gain a (u-v) := by
  dsimp [gain]; simp only [abs,max_def]; split_ifs <;> linarith

/-- **A distinguished edge guarantees half its weight in expected improvement.**
In a finite nonnegatively weighted star, let the distinguished edge have weight $a$.
Let $G$ be the average of `gain a (rest w c)` over all sign vectors $c$ of the other
neighbors. Then $G$ equals half the average of the maximum of $a$ and the absolute signed
load, and $G\ge a/2$. Read with `conditional`, $G$ is the expected gain of choosing the
center last over an independent center when the other neighbors take fair independent sides;
the theorem proves the averaged identity, not this link to cuts. $G$ equals $a/2$ exactly when $a$
dominates the sum of all remaining weights. Zero weights and an empty remaining family are
included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan evaluates the expected size of an
unweighted random cut. The improvement and the dominance criterion for equality here are proved
for one optimized final vertex. -/
theorem guarantee [DecidableEq I] (a : ℝ) (w : I → ℝ) (ha : 0 ≤ a) (nw : ∀ i, 0 ≤ w i) :
    let N : ℝ := Fintype.card (I → Bool); let G := (∑ c,gain a (rest w c))/N
    (∀ r : ℝ,gain a r=max a |r|/2) ∧
      G=(∑ c : I → Bool,max a |rest w c|)/(2*N) ∧ a/2 ≤ G ∧ (G=a/2 ↔ ∑ i,w i ≤ a) := by
  classical
  intro N G
  have np : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have formula r : gain a r=max a |r|/2 := by
    unfold gain; simp only [abs,max_def]; split_ifs <;> linarith
  have low c : a/2 ≤ gain a (rest w c) := by rw [formula]; linarith [le_max_left a |rest w c|]
  have lb : a/2 ≤ G := by
    apply (le_div_iff₀ np).mpr
    have h := sum_le_sum (s := univ) (fun c _ ↦ low c)
    simpa [N,mul_comm] using h
  refine ⟨formula,?_,lb,⟨?_,?_⟩⟩
  · dsimp [G]; simp_rw [formula,← sum_div]; ring
  · intro eq; have z : (∑ c,(gain a (rest w c)-a/2))=0 := by
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]; change _-N*(a/2)=0
      have h := (div_eq_iff np.ne').mp eq; linarith
    have h := (sum_eq_zero_iff_of_nonneg (fun c _ ↦ sub_nonneg.mpr (low c))).mp z
      (fun _ ↦ true) (mem_univ _)
    simp only [formula,rest,ite_true] at h
    linarith [le_max_right a |∑ i,w i|,le_abs_self (∑ i,w i)]
  · intro dominates; have exactG c : gain a (rest w c)=a/2 := by
      rw [formula,max_eq_left]; apply le_trans (abs_sum_le_sum_abs _ univ)
      have pt i : |if c i then w i else -w i|=w i := by cases c i <;> simp [abs_of_nonneg (nw i)]
      simpa only [pt] using dominates
    dsimp [G]; simp_rw [exactG,sum_const,card_univ,nsmul_eq_mul]; change N*(a/2)/N=_; field_simp

end MathlibExt.Combinatorics.LastVertexCutGain
