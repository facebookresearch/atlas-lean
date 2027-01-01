# Range cancellation and C⁴ instability in two-profile identification

Fix the spatial coordinate on a known bounded interval $I=(l,r)$ with $l < r$
and fix the time unit. For smooth real coefficients $a,b$ on $[l,r]$ with
$a>0$ throughout, consider the Dirichlet evolution $T_t=aT_{xx}+bT_x$.
The initial temperature is one in $L^2(I,\rho\,dx)$ and the endpoint
temperatures are zero for $t>0$. Here $p(x)=\exp(\int_l^x b/a)$ and
$\rho=p/a$. Take $T(t)=e^{-tA}1$ by Borel functional calculus for the
nonnegative self-adjoint operator $A$ represented by the form
$\int_I p\,\overline{g'}f'\,dx$ on $H^1_0(I)$.

A pair of real smooth functions $u,w$ on $[l,r]$ is a record of this
experiment if for some such $a,b$ the continuous representatives satisfy

$$
u(x)=\int_0^\infty T(t,x)\,dt,\qquad
w(x)=2\int_0^\infty tT(t,x)\,dt.
$$

Put $v=w-u^2$ and $N=v''+2(u')^2$. Derivatives at the endpoints are
one-sided. The pair is a record **if and only if** all three conditions hold:

1. Both $u$ and $v$ vanish at the endpoints. The only zero of $v'$ on
   $[l,r]$ is a point $z\in(l,r)$.
2. At $z$, the zero of $v'$ has order exactly $k=1$ if $u'(z)\ne0$ and
   exactly $k=3$ if $u'(z)=0$. Also $N^{(j)}(z)=0$ for $0\le j < k$.
3. With $c=-N/v'$ off $z$ and its smooth extension at $z$ by cancellation,
   $u''+cu' < 0$ everywhere on $[l,r]$.

The record determines both coefficients uniquely:

$$
a=-\frac{1}{u''+cu'},\qquad b=ac.
$$

The extension has value $c(z)=-N^{(k)}(z)/v^{(k+1)}(z)$. Explicitly,
with every derivative on the right evaluated at $z$,

$$
c(z)=\begin{cases}
-\dfrac{v^{(3)}+4u'u''}{v''},& k=1,\\[6pt]
-\dfrac{v^{(5)}+12u''u^{(3)}}{v^{(4)}},& k=3.
\end{cases}
$$

The drift at the peak is not continuous in the $C^4$ norm of the two
profiles. On $(-1,1)$ there are smooth coefficient pairs $(a_\delta,b_\delta)$,
$0 < \delta < 1$, with $1/3\le a_\delta\le1$ and $|b_\delta|\le1/2$ on
$[-1,1]$. Their records $(u_\delta,w_\delta)$ converge in $C^4([-1,1])$
as $\delta\to0$ to those for $a=1/2$, $b=0$. Each $u_\delta$ and
$v_\delta=w_\delta-u_\delta^2$ has its unique critical point at zero,
yet $b_\delta(0)$ is the same positive number for every $\delta$.

## Depends on

- [Zero-boundary Sobolev spaces](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md)
- [Spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Dirichlet heat moments and the order of the variance peak](dirichlet-heat-moments-and-the-order-of-the-variance-peak.md)
- [Hadamard's lemma](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/exists-cont-diff-on-eq-add-apply-sub.md) for smooth division by $x-z$
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md) for a cutoff equal to one near zero

## Expansion

Separate cancellation at a simple or cubic zero from the verification of
the reconstructed Dirichlet equations. For the stability question, compare
control of four derivatives with the fifth derivative at a common peak.

## Sources

- The range criterion, reconstruction and instability are derived here.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), §9.1, (9.1)–(9.2), printed p. 217, for the weighted Sturm–Liouville expression and Hilbert space (not read; unverified).
