# Holomorphic germs from moduli on a discrete spiral

Fix $0<\rho<1$ and $\theta\in\mathbb R$. At the labeled points $z_n=\rho^n e^{in\theta}$ observe the real numbers $y_n=\log|f(z_n)|$ for all sufficiently large integers $n$. Here $f$ is a holomorphic germ at zero, not identically zero. Write its local expansion uniquely as

$$ f(z)=a z^m\exp\!\left(\sum_{k\ge1}c_k z^k\right),\qquad a\ne0,\quad m\in\mathbb Z_{\ge0}.$$

The exponent has zero constant term. The $c_k$ are coefficients of the **normalized logarithm**, not of $f$. Exact readings recover $m$ and $|a|$. If $\theta/\pi$ is irrational, they recover every $c_k$, hence $f$ up to one constant phase. If $\theta/\pi=p/q$ in lowest terms, $q>0$, they recover $c_k$ for $q\nmid k$ and $\operatorname{Re}c_k$ for $q\mid k$. Two germs give identical readings on a tail exactly when, in the rational case,

$$ g(z)=\eta f(z)\exp(iH(z^q)),\qquad |\eta|=1,$$

where $H$ is a convergent power series at zero with real coefficients and $H(0)=0$. This includes a single ray and an alternating pair of opposite rays ($q=1$).

**Errors at the scale of one coefficient.** Suppose $\theta/\pi$ is irrational, $N\ge1$ and $\varepsilon\ge0$. Let the observed real sequence now satisfy

$$\limsup_{n\to\infty}\rho^{-Nn}\,|y_n-\log|f(z_n)||\le\varepsilon.$$

The order, leading modulus and every $c_k$ with $k<N$ are still determined exactly. For any admissible record compute these quantities, put

$$ b_n=\rho^{-Nn}\left[y_n-mn\log\rho-\log|a|-\sum_{k=1}^{N-1}\rho^{kn}\operatorname{Re}(c_ke^{ikn\theta})\right],$$

and form the closed set

$$ S(y)=\{c\in\mathbb C:\limsup_n|b_n-\operatorname{Re}(c e^{iNn\theta})|\le\varepsilon\}.$$

This is the exact set of feasible $c_N$. For absolute complex error, the least worst-case error over all rules using the entire tail is

$$\inf_{A}\ \sup_{f,y\ \mathrm{admissible}} |A(y)-c_N(f)|=\frac{2\varepsilon}{\sqrt3}.$$

A center of the smallest enclosing disc of $S(y)$ gives an optimal rule. For $\varepsilon>0$ three explicit entire zero-free functions admit the same data and attain the lower bound. The error model is for **log-modulus** and its limit superior; this is not a finite-sample claim or an assertion for fixed additive noise in the modulus.

## Depends on

- [Analytic Rep](../../../several-complex-variables/rings-of-convergent-power-series/analytic-rep.md)
- [Taylor Coeff](../../../several-complex-variables/rings-of-convergent-power-series/taylor-coeff.md)

## Proof depends on

- [The Taylor series of a holomorphic map converges to it](../../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md)
- [Weyl's equidistribution criterion](../../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-criterion.md)
- [Jung's theorem](../../../../../Geometry/euclidean-geometry/spheres/jung.md)

## Expansion

A good expansion links these prerequisites:

- The unique factorization $f=az^m\exp(h)$ of a nonzero germ, with $h$ a convergent series without constant term (a holomorphic logarithm of a unit near zero).
- On the circle of radius $r$, the real part of $c_kz^k$ is the angular mode $r^k\operatorname{Re}(c_ke^{ik\phi})$, regular at the center (Ivrii, §6.4.1, (6.4.7)–(6.4.10), printed p. 227).
- Recovery of $c$ from $\operatorname{Re}(ce^{in\alpha})+o(1)$ by Cesàro means when $e^{2i\alpha}\ne1$.
- Along every tail, the angles $nN\theta$ come arbitrarily close to every point of the circle modulo $2\pi$ when $\theta/\pi$ is irrational.
- Existence of a smallest enclosing disc of a nonempty compact planar set.
- Among three points at mutual distance $2\varepsilon$, every point of the plane is at distance at least $2\varepsilon/\sqrt3$ from one of them.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.7)–(6.4.10), printed p. 227, for the angular modes and the radial powers regular at the center of a disc.

The main result is derived here.
