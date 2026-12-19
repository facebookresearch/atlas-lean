/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-!
# The norm with inseparable embedding multiplicity

Restriction gives a bijection on embeddings when one passes to the maximal separable
subfield. After raising an element to a suitable power of the exponential characteristic,
its norm can be computed there. Injectivity of Frobenius removes this auxiliary power.

## References

* Brian Conrad, Math 210B, *Norm and trace*, proof of Theorem 3.2, pp. 4–5,
  <https://math.stanford.edu/~conrad/210BPage/handouts/normtrace.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **The norm is a product over embeddings, raised to the inseparable degree.**
Let $L/K$ be a finite field extension and let $C$ be an algebraically closed field that is a
$K$-algebra (not necessarily algebraic over $K$). For every $x∈L$, the image in $C$ of the norm
$N_{L/K}(x)$ equals the product of $\sigma(x)$ over all $K$-algebra embeddings
$\sigma\colon L→C$, raised to the inseparable degree $[L:K]_i$. The product has one factor per
embedding, even when several embeddings take the same value at $x$.

Source: Brian Conrad, Math 210B, *Norm and trace*, proof of Theorem 3.2, pp. 4–5,
<https://math.stanford.edu/~conrad/210BPage/handouts/normtrace.pdf>, for embeddings into an
algebraic closure of $K$. The version for an arbitrary algebraically closed $K$-algebra $C$ is
derived here. -/
public theorem inseparable_embedding_norm (K L C : Type*) [Field K] [Field L] [Field C]
    [Algebra K L] [Algebra K C] [FiniteDimensional K L] [IsAlgClosed C] (x : L) :
    algebraMap K C (Algebra.norm K x) = (∏ σ : L →ₐ[K] C, σ x) ^ Field.finInsepDegree K L := by
  classical
  let S := separableClosure K L
  let e : (L →ₐ[K] C) ≃ (S →ₐ[K] C) := Equiv.ofBijective _
    (IsPurelyInseparable.bijective_restrictDomain S L K C)
  have inSub (s : S) : algebraMap K C (Algebra.norm K (algebraMap S L s)) =
      (∏ σ : L →ₐ[K] C, σ (algebraMap S L s)) ^ Field.finInsepDegree K L := by
    rw [← Algebra.norm_norm (S := S),Algebra.norm_algebraMap,map_pow,map_pow,
      Algebra.norm_eq_prod_embeddings K C s]
    apply congrArg (fun z : C ↦ z ^ Module.finrank S L)
    exact (Fintype.prod_equiv e _ _ (fun _ ↦ rfl)).symm
  let p := ringExpChar K
  let : ExpChar S p := expChar_of_injective_ringHom (algebraMap K S).injective p
  let : ExpChar C p := expChar_of_injective_ringHom (algebraMap K C).injective p
  obtain ⟨n,y,hy⟩ := IsPurelyInseparable.pow_mem S p x
  apply iterateFrobenius_inj C p n
  change (algebraMap K C (Algebra.norm K x))^(p^n) = _^(p^n)
  rw [← map_pow,← map_pow,pow_right_comm,← Finset.prod_pow]
  simpa only [← map_pow,← hy] using inSub y

end MathlibExt.NumberTheory
