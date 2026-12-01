# Cohen–Macaulay module over a Noetherian local ring

Let $(R, \mathfrak m)$ be a Noetherian local ring and $M$ a finitely generated $R$-module. Then
$M$ is *Cohen–Macaulay* if $\dim \operatorname{Supp}(M) = \operatorname{depth} M$, where
$\operatorname{depth} M$ is its [depth](local-depth.md) over $R$. It is *maximal
Cohen–Macaulay* if $\operatorname{depth} M = \dim R$.

The cited source sets $\dim \emptyset = -\infty$, the Krull dimension of the empty space, and
gives the zero module depth $\infty$. A Noetherian local ring is a
[Cohen–Macaulay local ring](cohen-macaulay-local-ring.md) when it is Cohen–Macaulay as a module
over itself. Over a Noetherian ring that need not be local, a finitely generated module is called
Cohen–Macaulay when all of its localizations at primes are.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: Noetherian rings; local rings.

## Depends on

- [Depth of a module over a local ring](local-depth.md)
- [Support of a module](../../modules/module-support.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)

## Remarks

- With these conventions the zero module is not Cohen–Macaulay.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.103 (Cohen-Macaulay modules), Definitions 10.103.1,
  10.103.8 and 10.103.12, <https://stacks.math.columbia.edu/tag/00N2>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.72 (Depth), Definition 10.72.1, <https://stacks.math.columbia.edu/tag/00LI>.
- The Stacks Project, version a04446e (28 July 2026), Section 5.10 (Krull dimension), Definition 5.10.1, <https://stacks.math.columbia.edu/tag/0055>.
