# The chase grid initialization rule fires exactly once

In the computation-grid signature, fix an initial state $s_0\in Q$. Let $\Sigma$ be a finite set of tuple-generating dependencies whose sole empty-body rule is

$$
\top\to\exists w,x,y,z\,\bigl(T(w,B,x)\land T(x,\square,y)\land H(x,s_0,y)\land T(y,E,z)\bigr),
$$

where $\top$ denotes the empty conjunction. In every maximal standard chase sequence starting from the empty instance with $\Sigma$, this rule fires exactly once, at the first step. Here maximal means that the sequence is infinite or that its last instance has no applicable step.

## Depends on

- [Relational signature for the chase computation grid](chase-grid-signature.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Restricted chase sequences and their termination](restricted-chase-sequences.md)

## Proof depends on

None.

## Sources

- Michael Meier, Michael Schmidt and Georg Lausen, "On chase termination beyond stratification", Proceedings of the VLDB Endowment 2(1), 970–981 (2009), doi:10.14778/1687627.1687737; arXiv:0906.4228v2, Section 4.1, Theorem 8, proof sketch, item 1 and the paragraph following item 8.
