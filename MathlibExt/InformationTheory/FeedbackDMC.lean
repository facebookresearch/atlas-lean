/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import Mathlib.Order.LiminfLimsup

@[expose] public section

open Filter Topology Finset
open scoped ENNReal

namespace InformationTheory.FeedbackDMC

variable {A B : Type*} [Fintype B]

/-- **Fixed-length code with noiseless feedback.** The output alphabet is finite. Before channel
use $i$, the input can depend on the uniform message and the first $i$ output symbols, but not
the current or future outputs. After all $n$ uses the decoder estimates the message from the
complete output word.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §23.1, Definition 23.1. -/
structure Code (A B : Type*) (n M : ℕ) where
  encode : (i : Fin n) → Fin M → (Fin i.val → B) → A
  decode : (Fin n → B) → Fin M

/-- **Conditional output-word probability.** Given message $m$, a length-$n$ output word has
probability equal to the product of its symbol probabilities, each evaluated at the input chosen
from $m$ and the strictly earlier outputs.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §23.1, Definition 23.1. -/
noncomputable def Code.wordProb {n M} (c : Code A B n M) (W : A → PMF B) (m : Fin M)
    (y : Fin n → B) : ℝ :=
  ∏ i, (W (c.encode i m (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩)) (y i)).toReal

/-- **Average error of a feedback code.** For $M>0$ equiprobable messages, average the
probabilities that the decoded word names a different message. With $M=0$ the empty average
is zero by convention.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §23.1, Definition 23.1. -/
noncomputable def Code.error {n M} (c : Code A B n M) (W : A → PMF B) : ℝ :=
  (∑ m, ∑ y, if c.decode y = m then 0 else c.wordProb W m y) / M

/-- **History-independent encoder.** For fixed time $i$ and message $m$, the transmitted
symbol is the same for every possible output history of length $i$.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §23.1, Definition 23.1, ordinary-code subclass. -/
def Code.noFeedback {n M} (c : Code A B n M) : Prop :=
  ∀ i m u v, c.encode i m u = c.encode i m v

/-- **Optimal fixed-length log message size.** For blocklength $n$ and error tolerance
$\epsilon$, take the supremum of $\log_2 M$ over codes with positive size $M$ and average
error at most $\epsilon$, allowing or disallowing causal feedback as specified.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §19.1, Definitions 19.2–19.3, p. 373 (ordinary codes), and §23.1, Definition
23.2, p. 443 (feedback codes), for the optimal size and the fixed-error rate. The logarithms here
are in bits.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
noncomputable def bestLogSize (W : A → PMF B) (feedback : Bool) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (M : ℕ) (_ : 0 < M) (c : Code A B n M) (_ : feedback = true ∨ c.noFeedback)
    (_ : c.error W ≤ ε), ENNReal.ofReal (Real.logb 2 M)

/-- **Rate at fixed error tolerance.** With or without feedback, the rate at $\epsilon$ is
the blocklength liminf of the optimal log message size divided by the blocklength.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §19.1, Definitions 19.2–19.3, p. 373 (ordinary codes), and §23.1, Definition
23.2, p. 443 (feedback codes), for the optimal size and the fixed-error rate. The logarithms here
are in bits.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
noncomputable def rate (W : A → PMF B) (feedback : Bool) (ε : ℝ) : ℝ≥0∞ :=
  liminf (fun n : ℕ => bestLogSize W feedback n ε / n) atTop

-- The causally conditioned product normalizes even though the input depends on past outputs.
private theorem sum_causal (W : A → PMF B) (n : ℕ) (f : (i : Fin n) → (Fin i.val → B) → A) :
    (∑ y : Fin n → B, ∏ i, (W (f i (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩)) (y i)).toReal) =
      1 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let mass (y : Fin (n + 1) → B) :=
      ∏ i, (W (f i (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩)) (y i)).toReal
    change ∑ y, mass y = 1
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => B)).sum_comp mass,
      Fintype.sum_prod_type, Finset.sum_comm]
    let prev (i : Fin n) := f i.castSucc
    have eq (y : Fin n → B) (b : B) : mass (Fin.snoc y b) =
        (∏ i, (W (prev i (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩)) (y i)).toReal) *
          (W (f (Fin.last n) y) b).toReal := by
      dsimp only [mass]; rw [Fin.prod_univ_castSucc]; congr 1
      · apply Finset.prod_congr rfl; intro i _
        simp only [Fin.snoc_castSucc, prev]; congr 4
        funext j; exact Fin.snoc_castSucc (α := fun _ => B) b y ⟨j.val, j.isLt.trans i.isLt⟩
      · simp only [Fin.snoc_last]; congr 4
        funext j; exact Fin.snoc_castSucc (α := fun _ => B) b y j
    change (∑ y, ∑ b, mass (Fin.snoc y b)) = 1
    simp_rw [eq, ← Finset.mul_sum]
    have norm (q : PMF B) : ∑ b, (q b).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun b _ => q.apply_ne_top b),
        ← tsum_fintype (L := .unconditional _), q.tsum_coe]; simp
    simp only [norm, mul_one]
    exact ih prev

theorem Code.sum_wordProb {n M} (c : Code A B n M) (W : A → PMF B) (m : Fin M) :
    ∑ y, c.wordProb W m y = 1 := sum_causal W n (fun i => c.encode i m)

/-- **Ordinary codes remain available with feedback.** For a memoryless channel $W$ with finite
output alphabet, at any error tolerance, the fixed-length asymptotic rate without feedback is no
larger than the rate with feedback.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §23.1, p. 443, opening of the proof of Theorem 23.3, for the observation that
ordinary coding is available with feedback. Here the inequality is proved at each fixed error
tolerance by including the ordinary codes at each blocklength.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem rate_le_feedback (W : A → PMF B) (ε : ℝ) : rate W false ε ≤ rate W true ε := by
  apply liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_left
  refine iSup_le fun M => iSup_le fun hM => iSup_le fun c => iSup_le fun _ => iSup_le fun h => ?_
  exact le_iSup_of_le M (le_iSup_of_le hM (le_iSup_of_le c
    (le_iSup_of_le (Or.inl rfl) (le_iSup_of_le h le_rfl))))

end InformationTheory.FeedbackDMC
