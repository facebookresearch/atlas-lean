# Sobolev energy of a piecewise linear radial cutoff

**Lemma (Kinnunen, §4.2, proof of Lemma 4.11 and Remark 4.12(1), p. 99).** Let $n$ be a positive integer, $1<p<\infty$, $x\in\mathbb R^n$, and $r>0$. Write $|y-x|$ for the Euclidean norm of $y-x$, $B(x,r)$ for the open Euclidean ball, and $|B(x,r)|$ for its Lebesgue volume. Define

$$
u(y)=\begin{cases}
1 & \text{if } |y-x|<r,\\
2-|y-x|/r & \text{if } r\le |y-x|<2r,\\
0 & \text{if } |y-x|\ge 2r.
\end{cases}
$$

Then $u\in W^{1,p}(\mathbb R^n)$, and the Euclidean norm of its weak gradient satisfies $|\nabla u|\le r^{-1}$ Lebesgue-almost everywhere. Its full Sobolev energy satisfies

$$
\int_{\mathbb R^n}\bigl(|u(y)|^p+|\nabla u(y)|^p\bigr)\,dy
\le (1+r^{-p})|B(x,2r)|.
$$

**Proof.** The radial profile takes values in $[0,1]$, is continuous at both break radii, and is $r^{-1}$-Lipschitz. Since distance to $x$ is $1$-Lipschitz, $u$ is also $r^{-1}$-Lipschitz. Define the vector field

$$
g(y)=\begin{cases}
-\dfrac{y-x}{r|y-x|} & \text{if } r<|y-x|<2r,\\
0 & \text{otherwise}.
\end{cases}
$$

To check that $g$ is the weak gradient, fix a coordinate $j\in\{1,\ldots,n\}$ and a smooth compactly supported test function $\varphi$ on $\mathbb R^n$. Hold the other coordinates fixed and use $t=y_j$ as the variable on the resulting line. Each of the two spheres $|y-x|=r$ and $|y-x|=2r$ meets the line in at most two points. On the intervals between those points, the classical derivative of $u$ with respect to $t$ is the $j$th component $g_j$: differentiating the distance gives $(y_j-x_j)/|y-x|$ on the annulus, and $u$ is constant on the other intervals. One-variable integration by parts on these intervals gives the line integral of $u\,\partial_j\varphi$ as minus the line integral of $g_j\varphi$. The boundary terms cancel at each break point because $u\varphi$ is continuous, and vanish at the two ends of the line because $\varphi$ has compact support. Both integrands are bounded and compactly supported, so Fubini's theorem over the remaining coordinates gives

$$
\int_{\mathbb R^n}u\,\partial_j\varphi\,dy
=-\int_{\mathbb R^n}g_j\varphi\,dy.
$$

For $n=1$, the line identity is already the displayed identity. Thus every component of $g$ is the corresponding weak derivative. Its norm is $r^{-1}$ on the open annulus and zero elsewhere. Both $u$ and $g$ vanish outside $B(x,2r)$; integrating $|u|^p\le 1$ and $|g|^p\le r^{-p}$ over that finite-volume ball proves Sobolev membership and the energy estimate.

The cutoff equals $1$ throughout $B(x,r)$, which is an open neighborhood of itself and of every subset of it. For $0<r\le1$, the factor $1+r^{-p}$ is at most $2r^{-p}$; for $r\ge1$, it is at most $2$. Since $|B(x,2r)|=(2r)^n|B(0,1)|$, these give energy bounds of $2^{n+1}|B(0,1)|r^{n-p}$ and $2^{n+1}|B(0,1)|r^n$, respectively.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): verify the defining test-function identity by one-variable integration by parts on each smooth interval, as in Kinnunen, §1.1, Example 1.7, p. 4.
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md): apply Fubini's theorem to the positive and negative parts of the bounded, compactly supported test integrands, using the coordinate-line argument in Kinnunen, §2.6, proof of Theorem 2.36, pp. 58–59.
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): integrate the pointwise bounds for the two energy terms.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): scale the volume of the support ball from the unit ball.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §4.2, [proof of Lemma 4.11 and Remark 4.12(1), p. 99](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=102), for the cutoff and energy estimates; §4.1, [Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95), for the open-neighborhood condition.
- Kinnunen, *Sobolev Spaces*, §1.1, [Example 1.7, p. 4](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7), for cancellation at a change of formula in one variable; §2.6, [proof of Theorem 2.36, pp. 58–59](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=61), for passing from coordinate-line identities to the weak derivative by Fubini's theorem.
