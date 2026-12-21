# The derivative of a local holomorphic real-part representation has real residue

Let $u$ be a nonnegative real harmonic function on the punctured unit disc $0<|z|<1$. On each disc contained in this punctured disc, choose a holomorphic function $F$ with $\operatorname{Re}F=u$. The local derivatives $F'$ define one holomorphic function $\varphi$ on the punctured disc. Its residue at the puncture is real:

$$\operatorname{Im}\operatorname{Res}_{z=0}\varphi(z)=0.$$

It is the derivatives that agree on overlaps. A single holomorphic function on the whole punctured disc with real part $u$ is not assumed.

## Depends on

- [Is Harmonic On](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonicity is in the two real coordinates of the complex plane.
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): the local functions are holomorphic on discs that avoid the origin.
- [Complex derivative at a point](../../cauchy-riemann-equations/complex-derivative.md): take the complex derivative of each local function.
- [Residue of a function at a point](../residue-theorem/residue.md): take the residue of the resulting holomorphic function at the isolated puncture.

## Proof depends on

- [Harmonic functions on simply connected domains are real parts](../../../../potential-theory/exists-differentiable-on-re-eq-of-harmon.md): a local holomorphic representative exists on each disc. On any nonempty overlap of two such discs, which is convex, two representatives with the same real part differ by a constant. Thus their derivatives agree.
- [Holomorphic functions of several variables are smooth](../../../several-complex-variables/regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md): in one complex variable each local holomorphic function has holomorphic derivative, so the common derivative $\varphi$ is holomorphic off zero.
- [Fundamental theorem of contour integration](../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): subdivide a positively oriented circle $|z|=r$, $0<r<1$, into arcs in the local discs. The integral of $\varphi$ on each arc is the increment of its local $F$. The real parts of those increments telescope, since each is the endpoint difference of the same single-valued $u$. Hence the full circle integral has real part zero.
- [The residue as a circle integral](../residue-theorem/residue-eq-circle-integral.md): that integral equals $2\pi i\operatorname{Res}_{0}\varphi$. Its real part is $-2\pi\operatorname{Im}\operatorname{Res}_{0}\varphi$, so the residue is real, not necessarily zero.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=185), v1.10 (November 5, 2026), §7.3.1, proof of Theorem 7.3.2, pp. 184–185. The local derivatives are identified on [p. 184](https://www.jirka.org/ca/ca.pdf#page=184); on p. 185 Lebl singles out the logarithmic term and uses its single-valued real part to show that its coefficient is real. Local existence and uniqueness up to constants are Propositions 7.1.3(i) and 7.1.6, p. 167.
