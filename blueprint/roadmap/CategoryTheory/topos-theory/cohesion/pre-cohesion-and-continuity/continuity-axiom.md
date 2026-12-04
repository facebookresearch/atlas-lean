# Continuity and its epic and monic variants

Let $p_!\dashv p^*\dashv p_*\dashv p^!$ make $\mathcal E$ pre-cohesive relative to
$\mathcal S$, with both categories cartesian closed and extensive. Write
$\tau_A:p_!p^*A\to A$ for the invertible counit of $p_!\dashv p^*$.

For $X\in\mathcal E$ and $A\in\mathcal S$, the **continuity comparison**

$$
\gamma_{X,A}:p_!(X^{p^*A})\longrightarrow(p_!X)^A
$$

is the transpose of

$$
p_!(X^{p^*A})\times A
\xrightarrow{1\times\tau_A^{-1}}
p_!(X^{p^*A})\times p_!p^*A
\xrightarrow{\cong}p_!(X^{p^*A}\times p^*A)
\xrightarrow{p_!\mathrm{ev}}p_!X.
$$

The middle map is the inverse of the canonical product comparison for $p_!$.
The structure satisfies **Continuity** if every $\gamma_{X,A}$ is an isomorphism,
**epi-continuity** if every $\gamma_{X,A}$ is epic, and **mono-continuity** if every
$\gamma_{X,A}$ is monic. These conditions use the specified comparison, not the existence of
an arbitrary isomorphism between its source and target.

Continuity makes the pre-cohesive category a category of cohesion. Over $\mathbf{Set}$ the
comparison is the canonical map from the pieces of the power $\prod_{a\in A}X$ to
$\prod_{a\in A}p_!X$.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Monoidal closed category](../../../monoidal-categories/monoidal-closed-category.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Definitions 2.6–2.8, the paragraph following Proposition 3.4, and §9's
  opening construction. [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
- M. Menni, *Continuous cohesion over sets*, Theory and Applications of Categories 29 (2014),
  542–568, Definitions 2.5–2.6 and the following paragraph.
  [Paper](https://tac.mta.ca/tac/volumes/29/20/29-20.pdf).
