# Shifted superlevel bound from a half-volume zero set

Let $E\subseteq\mathbb R^n$ be Lebesgue measurable and let $f:E\to[0,\infty]$ be measurable. Suppose $Z=\{x\in E:f(x)=0\}$ satisfies $|Z|\ge |E|/2$, where $|\cdot|$ denotes Lebesgue measure. For every real $a$ and every $\lambda>0$,

$$
|\{x\in E:f(x)>\lambda\}|
\le |\{x\in E:|f(x)-a|>\lambda/2\}|.
$$

There is no finite-volume hypothesis on $E$. On an infinite-volume set the assumption means that $Z$ itself has infinite volume.

## Depends on

- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md): if $|a|\le\lambda/2$, every point in the left superlevel set belongs to the right one. If $|a|>\lambda/2$, the right set contains $Z$. For finite $|E|$, the left measure is at most $|E|-|Z|\le |Z|$; for infinite $|E|$, the right measure is infinite.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.3, Lemma 5.26, p. 137](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=140).
