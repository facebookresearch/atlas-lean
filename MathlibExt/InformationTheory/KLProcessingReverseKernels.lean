/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import MathlibExt.InformationTheory.ConditionalKLDivergence
import MathlibExt.InformationTheory.ReferenceOutputKL

namespace InformationTheory

open MeasureTheory ProbabilityTheory
open MathlibExt.InformationTheory.ReferenceOutputKL (klDiv_map_swap)

/-- **KL loss through a channel.** Let $X$ be a nonempty standard Borel space and $Y$ a
measurable space. Let $P,Q$ be probability measures on $X$ and $W$ a Markov kernel from $X$
to $Y$. Write $p,q$ for the respective output laws and $A_y,B_y$ for the corresponding
posterior input laws given output $y$. Then $D(P\|Q)=D(p\|q)+\int_Y D(A_y\|B_y)\,p(dy)$.
Equality $D(P\|Q)=D(p\|q)$ holds exactly when $D(p\|q)=+\infty$ or $A_y=B_y$ for
$p$-almost every $y$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.5, Theorem 2.17 and its proof, pp. 34–35, for (2.28) and the posterior
chain-rule decomposition. The chain rule in Theorem 2.16 assumes standard Borel spaces. Here
the output space need only be measurable, and equality also holds whenever output divergence
is infinite, irrespective of the posteriors.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem kl_processing_reverse_kernels {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (W : Kernel X Y) [IsMarkovKernel W] :
    let p := W ∘ₘ P
    let q := W ∘ₘ Q
    let A := posterior W P
    let B := posterior W Q
    klDiv P Q = klDiv p q + ∫⁻ y, klDiv (A y) (B y) ∂p ∧
      (klDiv P Q = klDiv p q ↔ klDiv p q = ⊤ ∨ A =ᵐ[p] B) := by
  let p := W ∘ₘ P
  let q := W ∘ₘ Q
  let A := posterior W P
  let B := posterior W Q
  have e : klDiv P Q = klDiv p q + klDiv (p ⊗ₘ A) (p ⊗ₘ B) := calc
    _ = klDiv (P ⊗ₘ W) (Q ⊗ₘ W) := (klDiv_compProd_left P Q W).symm
    _ = klDiv (p ⊗ₘ A) (q ⊗ₘ B) := by
      rw [show p ⊗ₘ A = _ from compProd_posterior_eq_map_swap,
        show q ⊗ₘ B = _ from compProd_posterior_eq_map_swap, klDiv_map_swap]
    _ = _ := klDiv_compProd_eq_add p q A B
  refine ⟨e.trans (congrArg (klDiv p q + ·) (klDiv_compProd_eq_lintegral p A B)), ?_⟩
  change klDiv P Q = klDiv p q ↔ klDiv p q = ⊤ ∨ A =ᵐ[p] B
  rw [e, ← Kernel.compProd_eq_iff, ← klDiv_eq_zero_iff]
  by_cases h : klDiv p q = ⊤
  · simp [h]
  · rw [or_iff_right h]; nth_rw 2 [← add_zero (klDiv p q)]
    exact ENNReal.add_right_inj h

end InformationTheory
