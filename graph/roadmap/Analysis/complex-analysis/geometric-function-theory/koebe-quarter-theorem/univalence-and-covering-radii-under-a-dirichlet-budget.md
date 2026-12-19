# Univalence and covering radii under a Dirichlet budget

Injectivity is not assumed: let $f$ be holomorphic on the open unit disk $\mathbb D$, with $f(0)=0$, $f'(0)=1$ and

$$
 \frac1\pi\int_{\mathbb D}|f'(z)|^2\,dA(z)\le1+E,\qquad E\ge0,
$$

where $dA$ is ordinary area. The largest $R\le1$ for which **every** such $f$ is injective on $R\mathbb D$ satisfies

$$
 R^2=1-\sqrt{\frac{E}{1+E}}.
$$

For $E>0$ injectivity even holds on the closed disk of radius $R$. For every $0<r\le R$, the largest open disk centered at zero guaranteed to lie in $f(r\mathbb D)$ has radius

$$
 C_E(r)=r-\sqrt{E\,[-\log(1-r^2)-r^2]}.
$$

For $E=0$ interpret this as $C_0(r)=r$ also at $r=1$. These are radii for a prescribed centered source disk and centered target disk, not for an unspecified univalent branch. The Dirichlet budget controls an integral of the squared derivative, not the unweighted area of the image as a set.

More precisely, for distinct $z,w\in\mathbb D$ write $l_j=(z^j-w^j)/(z-w)$ and $S(z,w)=\sum_{j\ge2}|l_j|^2/j$. The attainable values of $(f(z)-f(w))/(z-w)$ form the **closed** disk with center $1$ and radius $\sqrt{E S(z,w)}$. The least excess energy needed to collide these specific points is $1/S(z,w)$. All three sharpness statements have extremal functions in the class.

## Depends on

- [The Dirichlet space](../../analytic-function-spaces/dirichlet-space/dirichlet-space.md)

## Proof depends on

- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Absolute convergence of Taylor series in the Dirichlet space](../../analytic-function-spaces/dirichlet-space/summable-dirichlet-eval-terms.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [An injective holomorphic map has nonvanishing derivative](../injective-holomorphic-maps/deriv-ne-zero-of-inj-on.md)
- [The image of an open set under an injective holomorphic map is open](../injective-holomorphic-maps/is-open-image-of-inj-on.md)
- [Closed form of $\sum r^n/(n+1)$ for real $0<r<1$](../../analytic-function-spaces/dirichlet-space/has-sum-div-succ-pow-real.md)

## Related topics

- [Koebe quarter theorem](koebe-quarter.md): the quarter theorem starts with global univalence; here the Dirichlet budget first forces univalence on a specific centered subdisk.

## Sources

The main result is derived here.
