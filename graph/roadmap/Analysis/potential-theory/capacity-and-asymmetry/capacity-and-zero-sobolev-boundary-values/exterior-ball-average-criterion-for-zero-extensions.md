# Exterior ball averages characterize the zero-extension subspace

Let $\Omega\subseteq\mathbb R^n$ be open, $1<p<\infty$, and $U\in W^{1,p}(\mathbb R^n)$. Then $U$ is the zero extension of an element of $W^{1,p}_0(\Omega)$, as a whole-space Sobolev class, if and only if

$$
\lim_{r\downarrow0}\frac{1}{|B(x,r)|}\int_{B(x,r)}U(y)\,dy=0
$$

at every $x\in\mathbb R^n\setminus\Omega$ outside a set of $p$-capacity zero. Here $B(x,r)$ is the open Euclidean ball, $|B(x,r)|$ its Lebesgue volume. Membership on the left means that $U$ agrees Lebesgue-almost everywhere on **all** of $\mathbb R^n$ with a function equal to a member of $W^{1,p}_0(\Omega)$ inside $\Omega$ and zero outside.

For $A\subseteq\mathbb R^n$, $\operatorname{Cap}_p(A)$ is the infimum of the full energies

$$
\int_{\mathbb R^n}\bigl(|w|^p+|\nabla w|^p\bigr)\,dx
$$

of real $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. The weak gradient has Euclidean length, and the infimum is $+\infty$ if there are no such functions.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Quasicontinuous extension criterion on an open set](quasicontinuous-extension-criterion-on-an-open-set.md): converts quasi-everywhere vanishing of a quasicontinuous representative on the exterior into the zero-boundary condition.
- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): the ordinary average representative agrees with the given whole-space class Lebesgue-almost everywhere.
- [Zero extension preserves the Sobolev norm and extends each weak derivative](../../../function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/isometry-of-zero-extension-for-zero-boundary-data.md)
- [Sobolev representative from ball averages](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-of-sobolev-functions/sobolev-ball-averages-on-euclidean-space.md)

## Expansion


The zero-extension theorem gives the isometric embedding of $W^{1,p}_0(\Omega)$ into $W^{1,p}(\mathbb R^n)$. Complete the proof using the quasicontinuous ball-average representative (Theorem 4.31) and uniqueness of quasicontinuous representatives up to capacity zero (Theorem 4.27). Use Lemma 4.9 to pass from exterior vanishing outside a capacity-zero set to exterior vanishing Lebesgue-almost everywhere, so the identification with the zero extension holds on all of $\mathbb R^n$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, Theorem 4.37 and proof, pp. 117–118](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=120); [§1.9, Theorem 1.25 and Remark 1.26, pp. 22–23](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=25) for the identification by zero extension, and [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95). For the last implication see §4.2, Lemma 4.9, p. 98.
