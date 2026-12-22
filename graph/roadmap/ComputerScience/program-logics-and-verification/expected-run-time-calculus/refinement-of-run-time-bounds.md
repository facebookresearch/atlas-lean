# Refinement of run-time bounds

Let $f$ and $I$ be run-times, $C$ a program and $\xi$ a probabilistic guard, and write $F = F^{\langle \xi, C \rangle}_f$ for the [characteristic functional](characteristic-functional-of-a-loop.md) of $\mathbf{while}\ (\xi)\ \{C\}$ with respect to $f$. If $I$ bounds $\mathrm{ert}[\mathbf{while}\ (\xi)\ \{C\}](f)$ from above and $F(I) \preceq I$, then $F(I)$ lies between them: $\mathrm{ert}[\mathbf{while}\ (\xi)\ \{C\}](f) \preceq F(I) \preceq I$. Dually, if $I$ bounds it from below and $I \preceq F(I)$, then $I \preceq F(I) \preceq \mathrm{ert}[\mathbf{while}\ (\xi)\ \{C\}](f)$.

## Depends on

- [Characteristic functional of a loop](characteristic-functional-of-a-loop.md)

## Proof depends on

- [Basic properties of the expected run-time transformer](basic-properties-of-the-expected-run-time-transformer.md)
- [The least fixed point is a fixed point](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp-eq.md)

## Sources

- B. L. Kaminski, J.-P. Katoen, C. Matheja and F. Olmedo, "Weakest precondition reasoning for expected run-times of probabilistic programs", *Programming Languages and Systems (ESOP 2016)*, LNCS 9632, Springer, 2016, pp. 364–389, <https://doi.org/10.1007/978-3-662-49498-1_15>, author copy <https://users.dcc.uchile.cl/~folmedo/pubs/2016.ESOP.pdf>, with the same numbering as the extended version arXiv:1601.01001v2, <https://arxiv.org/abs/1601.01001v2>, whose appendices contain the proofs, Section 5.3, Theorem 7.
