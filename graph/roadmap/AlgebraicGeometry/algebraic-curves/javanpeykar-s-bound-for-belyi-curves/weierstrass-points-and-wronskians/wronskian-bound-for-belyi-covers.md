# Bound for the Wronskian differential of a Belyi cover

This node is still to be broken down. Let $\pi \colon Y \to X(2)$ be a
[Belyi cover](../belyi-cover-of-x2.md) with $Y$ of genus $g \ge 1$, and let $\lVert \mathrm{Wr}
\rVert_{\mathrm{Ar}}$ be the Arakelov norm of the
[Wronskian differential](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md) of $Y$, with divisor of
Weierstrass points $\mathcal{W}$. Then

$$\sup_{Y \setminus \operatorname{Supp} \mathcal{W}} \log \lVert \mathrm{Wr} \rVert_{\mathrm{Ar}}
\le 6378028 \, g (\deg \pi)^5.$$

## Depends on

- [Belyi covers of the modular curve $X(2)$ and their cusp charts](../belyi-cover-of-x2.md)
- [Genus of a compact Riemann surface](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)
- [Degree of a holomorphic map](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/degree.md)
- [Arakelov metrics](../../arakelov-invariants-of-curves/arakelov-green-function-proof/arakelov-metrics.md)
- [Wronskian differential and divisor of Weierstrass points](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md)

## Proof depends on

- [Bound for the Arakelov–Green function of a Belyi cover](../green-functions-and-the-jorgenson-kramer-bound/green-function-bound-for-belyi-covers.md)
- [Bound for the Arakelov form in the cusp charts of a Belyi cover](../arakelov-invariants/arakelov-form-in-cusp-charts.md)
- [The Arakelov $(1,1)$-form](../../arakelov-invariants-of-curves/arakelov-green-function-proof/arakelov-form.md)
- [Wronskian of a family of functions](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)
- [Cauchy's estimate for derivatives](../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-estimate-for-derivatives.md)
- [Hadamard's determinant inequality](../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/hadamard-s-determinant-inequality/hadamard-determinant-inequality.md)
- [Finite fibres](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/finite-preimage-singleton.md)
- [Nonconstant maps are surjective](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/surjective-of-degree-ne-zero.md)
- [The degree is the fibre degree over any point](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/degree-eq-fiber-degree.md)
- [$g \le \deg \pi$ for a map ramified above three points](../belyi-covers-and-their-models/genus-le-degree-of-riemann-hurwitz.md)
- [$\deg \pi \ge 3$ in positive genus](../belyi-covers-and-their-models/three-le-degree-of-riemann-hurwitz.md)

## Expansion

The remaining inputs are:

- the Riemann–Hurwitz formula for $\pi$ with ramification confined to the three cusp fibres;
- the covering of $Y$ by the cusp discs of radius $2^{-1/(2\deg \pi)}$;
- Cauchy's integral formula for derivatives of every order on a disc;
- the identity $\sum_{k=1}^g |f_k|^2 = 2gF$ in a cusp coordinate $w$, where an orthonormal
  basis of holomorphic differentials on $Y$ is written locally as $f_1\,dw,\ldots,f_g\,dw$
  and the Arakelov form as $i F\,dw \wedge d\overline{w}$;
- the local formula for $\log \lVert \mathrm{Wr} \rVert_{\mathrm{Ar}}$ away from the Weierstrass
  points, with the derivative of order $j$ in the Wronskian divided by $j!$ for $0 \le j < g$.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, Proposition 3.5.1 and its proof, pp. 111–112.
