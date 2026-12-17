# A curve has a finite morphism to the projective line

Let $k$ be a field and $C$ a curve over $k$, that is, a $k$-scheme that is proper, smooth of
relative dimension $1$ and geometrically irreducible. Then there is a finite morphism $C \to
\mathbb{P}^1_k$ over $k$.

## Depends on

None among the pages.

## Proof depends on

- [The function field of a curve is finite over a transcendental element](finite-over-a-transcendental-element.md)
- [Curves and function fields](curves-and-function-fields.md)
- [A morphism from a proper curve to a separated scheme is finite if nonconstant on each curve component](finite-morphism-from-a-proper-curve.md)


## Sources

- B. Köck, *Belyi's theorem revisited*, Beitr. Algebra Geom. 45 (2004), no. 1, 253–265, <https://www.emis.de/ft/11086>, proof of Theorem 3.3, p. 262, which starts by choosing "an arbitrary morphism"
  from the curve to the projective line defined over $\overline{\mathbb{Q}}$.
- The Stacks project, proof of Lemma 33.43.10 (Tag 0A27), <https://stacks.math.columbia.edu/tag/0A27>,
  whose claim takes an H-projective curve $X$ over $k$ and a closed point $x$ at which
  $\mathcal{O}_{X, x}$ is a discrete valuation ring, and builds from sections of
  $\mathcal{O}_X(nx)$ a nonconstant morphism $f \colon X \to \mathbb{P}^1_k$ that it shows to be
  finite; with Lemma 33.43.4 (Tag 0A26), <https://stacks.math.columbia.edu/tag/0A26>: a proper
  scheme of dimension at most $1$ over a field is H-projective. A curve as above is a curve in the
  Stacks sense, and its local rings at closed points are discrete valuation rings, as it is smooth
  of relative dimension $1$.
- The Stacks project, Theorem 53.2.6 (Tag 0BY1), <https://stacks.math.columbia.edu/tag/0BY1>, and
  Lemma 53.2.4 (Tag 0CCL), <https://stacks.math.columbia.edu/tag/0CCL>.
