# If an exponential is meromorphic at a puncture, its exponent extends holomorphically

Let $p\in\mathbb C$, $r>0$, and let $g$ be a single-valued holomorphic function on $0<|z-p|<r$. If $F(z)=\exp(g(z))$ is meromorphic at $p$ (its singularity is removable or a pole), then $F$ has a removable singularity there and $g$ extends holomorphically across $p$. In particular $F$ cannot have a pole at $p$.

## Depends on

- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): the exponent is defined and holomorphic on the entire punctured disc, not just on a slit disc.
- [Isolated singularity, removable singularity, pole and essential singularity](isolated-singularity-and-its-types.md): the removable singularities and poles of the statement; being meromorphic at $p$ means that the singularity at $p$ is removable or a pole.
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): use the complex exponential.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): remove the center of an open complex disc of positive radius.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): $F$ is nonzero off $p$, and the chain rule gives $F'/F=g'$ there.
- [Fundamental theorem of contour integration](../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): on each circle $|z-p|=s$ with $0<s<r$, the integral of $g'$ is zero since $g$ itself is a single-valued primitive.
- [Argument principle on a closed disc](../argument-principle/argument-principle-closed-ball-general.md): if $F$ is meromorphic at $p$, it has no zeros or poles elsewhere on a small closed disc. Its order at $p$ is finite because it is nonzero off $p$. The logarithmic-derivative integral is therefore $2\pi i$ times that order. Since the integral is zero, the order is zero: the extension is holomorphic and has nonzero value at $p$.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): write $A$ for the holomorphic extension of $F$. Near $p$, $A/A(p)$ lies in the right half-plane. Thus $L=\operatorname{Log}(A/A(p))$ is holomorphic there and $L'=A'/A$.
- [A function with zero derivative on a region is constant](../../cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): on the small punctured disc $g-L$ has derivative zero, so it is constant. Adding that constant to $L$ gives the required extension of $g$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=130), v1.10 (November 5, 2026), §5.2, Exercise 5.2.21, p. 130. The exponential singularity dichotomy is posed as an exercise there. The meromorphic case stated here is used explicitly with exponent $-\psi$ in the [proof of Theorem 7.3.2, p. 185](https://www.jirka.org/ca/ca.pdf#page=185), which rules out a pole and removes the singularity of the exponent. The argument principle is Theorem 5.4.1, pp. 136–137.
