# Positive point capacity for Sobolev exponents above the dimension

Let $1<p<\infty$ with $p>n$. Then every $x\in\mathbb R^n$ satisfies

$$
\operatorname{Cap}_p(\{x\})>0.
$$

For $E\subseteq\mathbb R^n$, use the full Sobolev energy:

$$
\operatorname{Cap}_p(E)=\inf_u\int_{\mathbb R^n}\bigl(|u(y)|^p+|\nabla u(y)|^p\bigr)\,dy.
$$

The infimum runs over real $u\in W^{1,p}(\mathbb R^n)$ for which some open $U\supseteq E$ satisfies $u\ge1$ Lebesgue-almost everywhere on $U$. Here $|\nabla u|$ is the Euclidean norm of the weak gradient; if there is no admissible $u$, the infimum is $+\infty$.

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): capacity is defined by an infimum in the extended nonnegative reals.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the localization uses a smooth cutoff supported in a ball around the point.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the proof compares values inside an admissibility ball with values outside the support of the cutoff.
- [Morrey estimate with the gradient on the same cube](../../../function-spaces/sobolev-embedding-theorem/morrey-estimate-with-the-gradient-on-the-same-cube.md): apply the estimate on a cube containing the two comparison points and bound the cube gradient norm by the whole-space norm.
- [Weak-gradient bound for a Sobolev cutoff](weak-gradient-bound-for-a-sobolev-cutoff.md): bounds the localized gradient by the full Sobolev energy with a constant independent of the admissibility radius.

## Expansion


Justify the choice of a smooth cutoff supported in $B(x,2)$ that equals one on the admissibility ball $B(x,r)$, where $0<r\le1$, with gradient bounded by $2$ independently of $r$. Compare a point in $B(x,r)$ with one in the open annulus $2<|z-x|<4$, choosing both where the Morrey representative agrees with the cutoff product. Combine the resulting oscillation bound with the cutoff gradient estimate to obtain a uniform positive lower bound for the admissible energy, then take the infimum.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §4.2, [Lemma 4.14, pp. 100–101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=103). The capacity is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95). The proof invokes [§3.3, Theorem 3.23, p. 75](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=78).
