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

More precisely, for distinct $z,w\in\mathbb D$ write $l_j=(z^j-w^j)/(z-w)$ and $S(z,w)=\sum_{j\ge2}|l_j|^2/j$. The attainable values of $(f(z)-f(w))/(z-w)$ form the **closed** disk with center $1$ and radius $\sqrt{E S(z,w)}$. The least excess energy needed to collide these specific points is $1/S(z,w)$. All three sharpness statements have extremal functions in the class, as specified below.

## Depends on

- [The Dirichlet space](../../analytic-function-spaces/dirichlet-space/dirichlet-space.md): the area integral is the Dirichlet integral, divided here by $\pi$. Write $f(z)=z+\sum_{j\ge2}a_jz^j$. The identity map has energy one, so $E$ is the available excess beyond the normalized linear part.

## Proof depends on

- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): on $|z|=\rho<1$ apply angular orthogonality to $f'$ (the differentiated Taylor expansion converges uniformly there). Integrating in polar coordinates up to $r<1$ gives $\pi^{-1}\int_{|z|<r}|f'|^2\,dA=r^2+\sum_{j\ge2} j|a_j|^2r^{2j}$. Indeed the term at degree $j-1$ contributes $2j^2|a_j|^2\int_0^r\rho^{2j-1}\,d\rho$. Monotonicity of the nonnegative sums and integrals as $r\uparrow1$ gives the full energy $1+\sum_{j\ge2}j|a_j|^2$. Hence the budget is equivalent to $\sum_{j\ge2}j|a_j|^2\le E$.
- [Absolute convergence of Taylor series in the Dirichlet space](../../analytic-function-spaces/dirichlet-space/summable-dirichlet-eval-terms.md): conversely every coefficient list with that bound defines a holomorphic function on $\mathbb D$: for $|z|\le h<1$ use Cauchy–Schwarz with $\sum_{j\ge2}h^{2j}/j<\infty$, and likewise for the differentiated series with $\sum_{j\ge2}j h^{2j-2}<\infty$. This is a weighted coefficient model with weights $j$ for the excess, fixed by the area normalization just proved. In particular all coefficient extremizers used below give actual functions.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the divided difference is $1+\sum_{j\ge2}a_j l_j$. The kernel norm $S$ is finite because $|l_j|\le j h^{j-1}$ with $h=\max(|z|,|w|)<1$. It is strictly positive: $l_2=z+w$, and if this vanishes then $w=-z\ne0$ and $l_3=z^2\ne0$. Cauchy–Schwarz bounds the modulus of the correction by $\sqrt{ES}$. Every value $1+d$ in this disk is realized by $a_j=d\,\overline{l_j}/(jS)$, of excess energy $|d|^2/S$. This list uniquely minimizes energy for the specified value: subtracting it leaves a list with $\sum a_j^{\rm rem}l_j=0$, orthogonal to it in the weighted coefficient norm. In particular $d=-1$ gives the unique collision extremizer at the minimum budget, and at every boundary point the displayed list is the only one at budget $E$.

At a point $z$ of modulus $h$, the derivative correction is the same linear functional with $l_j=jz^{j-1}$. Its squared norm is $D(h)=\sum_{j\ge2}j h^{2j-2}=(1-h^2)^{-2}-1$. Consequently $|f'(z)-1|\le\sqrt{ED(h)}$, increasing strictly in $h$ for $E>0$. Solving $ED(R)=1$ gives the claimed $R$. On the open disk of radius $R$, $\operatorname{Re}f'(z)>0$. For two distinct points in its closed disk the open connecting segment lies in the open disk. Integrating $f'$ on that segment gives a divided difference with strictly positive real part, proving injectivity even if the derivative vanishes at an endpoint. Here $R<1$ when $E>0$, so the boundary values used are ordinary holomorphic values.
- [An injective holomorphic map has nonvanishing derivative](../injective-holomorphic-maps/deriv-ne-zero-of-inj-on.md): fix any $z_0$ of modulus $R$ with $E>0$. Setting $a_j=-\overline{z_0}^{\,j-1}/D(R)$ makes $f'(z_0)=0$ and has excess energy $1/D(R)=E$. It is the only choice giving this critical point under the budget, by the same orthogonal-minimization argument. Since an injective holomorphic function on an open disk cannot have a critical point there, every larger concentric disk fails the universal injectivity assertion. The case $E=0$ gives just $f(z)=z$.
- [The image of an open set under an injective holomorphic map is open](../injective-holomorphic-maps/is-open-image-of-inj-on.md): let $E>0$ and $0<r\le R$. The continuous injective map of $\overline{r\mathbb D}$ is a homeomorphism onto its compact image, and $f(r\mathbb D)$ is open. Its boundary is exactly $f(\{ |z|=r\})$: compactness puts every closure point in the image of the closed disk, and points on the image of the circle are approached radially but are not images of interior points. Since $f(0)=0$, the largest centered open disk in this image has radius equal to the minimum of $|f(z)|$ on $|z|=r$ (a segment leaving the image must first hit its boundary).

For fixed $|z|=r$ the correction $f(z)-z$ has modulus at most $\sqrt{E H(r)}$, where $H(r)=\sum_{j\ge2}r^{2j}/j$. Apply [Closed form of $\sum r^n/(n+1)$ for real $0<r<1$](../../analytic-function-spaces/dirichlet-space/has-sum-div-succ-pow-real.md) with argument $r^2$: multiplying by $r^2$ and subtracting the $j=1$ term gives $H(r)=-\log(1-r^2)-r^2$. This is strictly less than $r$: $H(r)/r^2=\sum_{j\ge2}r^{2j-2}/j<D(r)$ and $ED(r)\le1$. Thus minimization of $|f(z)|$ gives at least the claimed positive radius. To attain it, choose any $z_0=re^{i\theta}$ and prescribe the opposite radial correction $d=-e^{i\theta}\sqrt{E H(r)}$. Take $a_j=d\,\overline{z_0}^{\,j}/(j H(r))$. The energy constraint is saturated and $f(z_0)=e^{i\theta}C_E(r)$ belongs to the boundary, which proves optimality even at $r=R$. Conversely any map attaining that smallest centered radius must attain it at some point of the boundary circle. Equality in the modulus bound and in the triangle inequality forces precisely this correction and this coefficient list at that point. For zero excess the identity gives the covering claim directly on every disk including the unit disk itself.

## Related topics

- [Koebe quarter theorem](koebe-quarter.md): the quarter theorem starts with global univalence; here the Dirichlet budget first forces univalence on a specific centered subdisk.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.20)–(4.5.22), printed p. 162, for Parseval and Fourier orthogonality in the angular variable. The normalized area-energy identity for holomorphic functions, exact two-point and collision laws, centered univalence and covering radii, and extremizers are deductions here.
