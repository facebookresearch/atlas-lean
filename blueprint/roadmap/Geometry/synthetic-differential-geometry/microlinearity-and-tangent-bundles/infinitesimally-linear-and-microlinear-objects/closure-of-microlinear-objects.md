# Limits and exponentials of microlinear objects

Fix a commutative ring $k$, a cartesian closed category $\mathcal E$ with finite
limits, and a commutative $k$-algebra object $R$. Use the finite Weil-algebra limit
cones in the definition of microlinearity relative to $(k,R)$.

Let $F:I\to\mathcal E$ be a small diagram of microlinear objects. If its limit
$L=\lim_i F(i)$ exists in $\mathcal E$, then $L$ is microlinear.
Moreover, if $M$ is microlinear and $N$ is any object of $\mathcal E$, then $M^N$
is microlinear.
In particular, products and equalizers of microlinear objects are microlinear.
No completeness assumption on $\mathcal E$ is imposed: the first assertion concerns
limits that exist.

## Proof sketch

For the limit assertion, exponentiation $(-)^X$ preserves the chosen limit, and
limits commute with limits. For the exponential assertion, use the natural
isomorphisms $(M^N)^X\cong(M^X)^N$ and the limit-preserving functor $(-)^N$.

## Depends on

- [Microlinear object](microlinear-object.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)

## Proof depends on

- [An object perceiving a cocone as a colimit](perceived-colimits.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Appendix D, the
  unnumbered closure paragraph immediately after the proof of Proposition D.1.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
