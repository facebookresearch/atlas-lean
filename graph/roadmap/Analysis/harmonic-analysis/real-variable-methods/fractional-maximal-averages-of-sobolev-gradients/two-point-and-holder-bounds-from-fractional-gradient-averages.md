# Two-point and Hölder bounds from fractional gradient averages

Let $n\ge1$, $0\le\alpha<1$ and $u\in W^{1,1}_{\mathrm{loc}}(\mathbb R^n)$ be real valued. Put $G=|\nabla u|$, the Euclidean length of its weak gradient. There is a constant $C(n,\alpha)$ and a Lebesgue-null set $E$ such that for **every** pair of distinct $x,y\notin E$, with $d=|x-y|$,

$$
|u(x)-u(y)|\le C(n,\alpha)d^{1-\alpha}
\bigl(M_{\alpha,4d}G(x)+M_{\alpha,4d}G(y)\bigr).
$$

Each term uses radii strictly between zero and $4d$ about its own center. The exceptional set does not depend on the pair.

If the unrestricted fractional maximal function $M_\alpha G$ is essentially bounded on $\mathbb R^n$, then $u$ has a representative $v$, equal to $u$ almost everywhere, satisfying

$$
|v(x)-v(y)|\le C(n,\alpha)\|M_\alpha G\|_{L^\infty}\,|x-y|^{1-\alpha}
\qquad (x,y\in\mathbb R^n).
$$

This is global Hölder control of differences (Lipschitz control for $\alpha=0$); it does not assert boundedness of $v$.

## Depends on

- [Fractional maximal function with a radius cutoff](fractional-maximal-function-with-a-radius-cutoff.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Essential supremum of a function](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)

## Proof depends on

- [Almost every point is a Lebesgue point, for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-almost-everywhere/ae-tendsto-average-norm-sub.md): the complement of the Lebesgue points is a single null set; the sharp two-point estimate of Lemma 5.48 works for all distinct points off it.
- [Sharp oscillation controlled by fractional gradient averages](sharp-oscillation-controlled-by-fractional-gradient-averages.md): apply (5.52) at the two centers with $R=4d$ in that sharp estimate of order $1-\alpha$. In the essentially bounded case each truncated supremum is bounded by the unrestricted one; discard also the null set where the essential bound fails.
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md): on the remaining dense set the Hölder estimate makes the values Cauchy along any sequence converging to a prescribed point. Completeness of the real line gives the continuation, and the estimate passes to limits.

## Expansion

Supply the common-null-set localized two-point inequality of Lemma 5.48, with exponent $1-\alpha$ and cutoff $4|x-y|$, used before inserting (5.52).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.5, Corollary 5.53, p. 150](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=153) and [Remark 5.54 and (5.55), p. 151](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=154).
