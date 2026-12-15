# A morphism from a proper curve to a separated scheme is finite

Let $k$ be a [field](../../../../Algebra/rings-and-fields/field.md) and $f \colon X \to Y$ a morphism of schemes over $k$. Assume:

1. $Y$ is separated over $k$,
2. $X$ is proper of dimension $\leq 1$ over $k$,
3. $f(Z)$ has at least two points for every irreducible component $Z \subset X$ of dimension $1$.

Then $f$ is finite.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)

## Expansion

- Prove that $f$ is proper from Morphisms, Lemma, Tag 01W6, as cited in the source proof.
- Prove that $f$ is finite over an open neighbourhood of each point $y \in Y$ that is the image of a closed point of $X$, from More on Morphisms, Lemma, Tag 02UP, or, when $Y$ is Noetherian, from Cohomology of Schemes, Lemma, Tag 02OH, as cited in the source proof.

## Sources

- The Stacks Project, `curves.tex` at revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Section 53.2 _Curves and function fields_ (Tag 0BXX), Lemma 53.2.4 (Tag 0CCL), <https://stacks.math.columbia.edu/tag/0CCL>.
