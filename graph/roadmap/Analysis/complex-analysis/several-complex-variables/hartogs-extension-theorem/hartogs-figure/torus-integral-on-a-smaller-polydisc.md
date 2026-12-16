# Cauchy integral inside a Hartogs figure

Let $f:H_{a,b}^{m,k}\to\mathbb C$ be holomorphic and fix $a<c<1$. Integrate in the $m$ shell variables over the product $\Gamma_c$ of positively oriented circles $|\xi_j|=c$. For $z\in(c\mathbb D)^m$ and $w\in\mathbb D^k$, set

$$F_c(z,w)=\frac{1}{(2\pi i)^m}\int_{\Gamma_c}\frac{f(\xi,w)\,d\xi_1\cdots d\xi_m}{\prod_{j=1}^m(\xi_j-z_j)}.$$

This function is holomorphic on $(c\mathbb D)^m\times\mathbb D^k$. It equals $f$ wherever this product meets the Hartogs figure.

## Depends on

- [The two-block Hartogs figure](two-block-figure.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability on the open domains.

## Proof depends on

- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../../../cauchy-theory/the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): apply the one-variable formula on successive circles with $w$ fixed in the inner block.
- [Identity theorem for holomorphic maps](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): continue equality from the inner block to the connected overlap.

## Expansion

Attach the holomorphic dependence under the product contour integral in the shell and parameter variables in the proof of Theorem 2.1.4, pp. 49–50.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.1, Theorem 2.1.4 and Figure 2.2, p. 49, proof on pp. 49–50; §1.1, Theorem 1.1.4, p. 16 (the multi-index notation is on p. 19).
