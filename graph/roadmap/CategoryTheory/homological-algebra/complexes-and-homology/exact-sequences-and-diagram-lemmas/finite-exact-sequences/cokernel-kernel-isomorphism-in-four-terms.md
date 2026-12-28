# The cokernel and kernel in four consecutive terms of an exact sequence

Let $S$ be an exact sequence of $n+3$ arrows in a balanced preadditive category, where $n$ is a natural number. For $0\leq k\leq n$, take the four consecutive objects beginning at index $k$, with numbering starting at zero:

$$
S_k\xrightarrow{f}S_{k+1}\xrightarrow{g}S_{k+2}\xrightarrow{h}S_{k+3}.
$$

Suppose the cokernel of $f$ and the kernel of $h$ exist. The middle arrow $g$ induces an isomorphism $u:\operatorname{coker} f\xrightarrow{\sim}\ker h$. With $p:S_{k+1}\to\operatorname{coker} f$ the cokernel projection and $i:\ker h\to S_{k+2}$ the kernel inclusion, this means $i\circ u\circ p=g$.

The category assumptions are those of [Balanced categories: definition](../../../../categories-and-functors/isomorphisms-equivalences-and-transport/balanced-categories/statement.md) and [Preadditive categories: definition](../../../../additive-and-abelian-categories/preadditive-categories/statement.md).

## Sources

Mathlib, [`CategoryTheory.ComposableArrows.Exact.cokerIsoKer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ExactSequenceFour.lean#L182-L186 "CategoryTheory.ComposableArrows.Exact.cokerIsoKer"), with the [ambient hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ExactSequenceFour.lean#L134-L139) and the [factorization of the middle arrow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ExactSequenceFour.lean#L189-L192 "CategoryTheory.ComposableArrows.Exact.cokerIsoKer_hom_fac").
