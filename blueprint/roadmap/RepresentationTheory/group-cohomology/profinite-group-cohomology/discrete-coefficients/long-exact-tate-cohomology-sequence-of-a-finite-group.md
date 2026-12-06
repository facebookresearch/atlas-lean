# The long exact Tate cohomology sequence of a finite group

Let $G$ be a finite group and $0 \to A \to B \to C \to 0$ an exact sequence of $G$-modules. There are connecting
homomorphisms $\delta \colon \hat H^n(G, C) \to \hat H^{n+1}(G, A)$ for all $n \in \mathbb{Z}$ between the
[Tate cohomology groups](../../tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md), and the sequence,
unbounded in both directions,

$$
\cdots \to \hat H^n(G, A) \to \hat H^n(G, B) \to \hat H^n(G, C) \xrightarrow{\delta} \hat H^{n+1}(G, A) \to \cdots
\qquad (n \in \mathbb{Z})
$$

is exact. It is obtained as the [long exact cohomology sequence](long-exact-cohomology-sequence.md) is, from the
complete (unrestricted) standard complex in all degrees $n \in \mathbb{Z}$.

## Expansion

Statement prerequisites:

- [Tate cohomology groups of a finite group](../../tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md),
  for $\hat H^n(G, -)$

Proof prerequisites:

- [Tate cohomology groups of a finite group](../../tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md),
  for the complex whose short exact sequence of complexes the snake lemma is applied to. Pinned Mathlib has the
  connecting map `TateCohomology.δ` and the exactness lemmas `TateCohomology.exact₁` and `TateCohomology.exact₃`.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §3, the remark after Theorem
  (1.3.2), p. 27.
- R. Sharifi, *Group and Galois Cohomology*, lecture notes, <https://www.math.ucla.edu/~sharifi/groupcoh.pdf>:
  Theorem 1.6.6.
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §0.
