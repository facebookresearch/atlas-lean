# Interval drift and diffusivity from two cooling moments

On a known bounded interval $I=(l,r)$ consider the Dirichlet evolution $T_t=LT$, $Lf=a f''+b f'$, with initial temperature one and zero endpoint temperatures for $t>0$. The coefficients are real and smooth up to both endpoints, with $a>0$ everywhere on $[l,r]$. The spatial coordinate and the time unit are fixed. Observe just the two spatial profiles

$$u(x)=\int_0^\infty T(t,x)\,dt,\qquad w(x)=2\int_0^\infty t T(t,x)\,dt,\qquad v=w-u^2.$$

Then $u,w$ determine **both** $a$ and $b$. The smooth function $v$ has a unique critical point $z$, a strict maximum. Away from $z$, including at the endpoints by one-sided differentiation, set

$$c=-\frac{v''+2(u')^2}{v'},\qquad a=-\frac1{u''+cu'},\qquad b=ac.$$

At $z$ there is no ambiguity in the missing value of $c$. If $u'(z)\ne0$, the zero of $v'$ is simple and $c(z)=-[v^{(3)}+4u'u'']/v''$ there. If $u'(z)=0$, the zero of $v'$ is exactly cubic and

$$v^{(4)}(z)=-4u''(z)^2<0,\qquad c(z)=-\frac{v^{(5)}(z)+12u''(z)u^{(3)}(z)}{v^{(4)}(z)}.$$

**Range test.** Given real smooth $u,w$ on the closed interval, form $v=w-u^2$ and $N=v''+2(u')^2$. These are records of such an experiment exactly under the following conditions:

1. $u$ and $v$ vanish at both endpoints. The derivative $v'$ has precisely one zero on the closed interval, an interior point $z$.
2. At $z$, $v'$ has order $k=1$ if $u'(z)\ne0$, or order $k=3$ if $u'(z)=0$. Also $N^{(j)}(z)=0$ for $0\le j<k$.
3. With $c=-N/v'$ extended smoothly at $z$ by cancellation, $u''+cu'<0$ throughout $[l,r]$.

This is exact identification, not a uniform stability estimate from four derivatives: even at constant coefficients, smooth records can converge in $C^4$ while the recovered drift at the common critical point stays a fixed distance from its original value. The examples have uniformly positive, bounded diffusivities and uniformly bounded drifts.

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](../weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/nondivergence-uniformly-elliptic-operator.md): $a f''+b f'$ is in nondivergence form. Positivity of its leading coefficient on the compact closed interval gives uniform ellipticity for each model; no relation such as $b=a'$ is imposed. All profile derivatives below refer to this same spatial coordinate.
- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md): the Dirichlet form domain is $H^1_0(I)$, with both endpoint traces zero. The initial constant belongs to the weighted $L^2$ space, not to this form domain; the temperature is not required to be continuous at the two initial corners.

## Proof depends on

- [Representation of a densely defined closed nonnegative form](../../operator-theory/spectral-theory/closed-nonnegative-form-representation.md): write $p(x)=\exp(\int_l^x b/a)$ and $\rho=p/a$. Then $Lf=\rho^{-1}(pf')'$. On $L^2(I,\rho\,dx)$ use the form $\int_I p\,\overline{g'}f'\,dx$ on $H^1_0(I)$. Since $p,\rho$ are bounded above and below by positive constants, the form is closed and dense. Its nonnegative self-adjoint operator $A$ acts as $-L$: testing against compactly supported functions gives $-(pf')'=\rho Af$ in distributions. For $Af\in L^2$ this implies $pf'\in H^1$, hence $f\in H^2$. Conversely integration by parts shows that every $H^2$ function with zero traces is in the domain. The Dirichlet evolution is $T(t)=e^{-tA}1$.
- [Poincaré inequality on W^{1,p}_0(U)](../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md): the finite-interval Poincaré inequality and the bounds on the weights give $A\ge\lambda_0 I$ for some $\lambda_0>0$. The elementary estimate $|f(x)|\le\sqrt{r-l}\,\|f'\|_2$ follows by integrating from $l$ for $H^1_0$ functions. It permits passage from the form norm to uniform spatial values when integrating the heat evolution.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): spectral calculus gives $\|A^{1/2}e^{-tA}\|\le C t^{-1/2}e^{-\lambda_0t/2}$ by bounding $\sqrt\lambda e^{-t\lambda}$ for $\lambda\ge\lambda_0$. Its application to the initial constant controls the form norm by Poincaré. Thus the integrals with multipliers $1$ and $t$ converge both in that norm and uniformly as spatial profiles. The scalar integrals of $e^{-t\lambda}$ and $t e^{-t\lambda}$ on the positive time axis equal $1/\lambda$ and $1/\lambda^2$. Truncating in time and passing to the spectral limit gives $u=A^{-1}1$, $w=2A^{-2}1$. Consequently the profiles satisfy the two ordinary Dirichlet problems $Lu=-1$, $Lw=-2u$. They are smooth up to the endpoints by integrating $(pf')'=\rho Lf$ and differentiating with smooth coefficients. In particular this reasoning does not differentiate corner-incompatible initial data. The product rule now gives $Lv=-2a(u')^2$, hence for $c=b/a$,

$$u''+c u'=-1/a,\qquad v''+c v'=-2(u')^2.$$

The two quotient formulas and the strict sign in condition 3 follow wherever $v'\ne0$.
- [Uniqueness for scalar linear equations through an integrating factor](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md): the integrating factor gives $(p u')'=-\rho<0$. Rolle's theorem and strict decrease show that $u'$ vanishes at just one interior point; it is positive before this point, negative after, and nonzero at the endpoints. Also $(p v')'=-2p(u')^2$: this is strictly negative except possibly at that single point, so $pv'$ is strictly decreasing on the entire closed interval. With $v(l)=v(r)=0$ the same argument gives its unique zero $z$ and the asserted signs of $v'$. If $u'(z)\ne0$ then $v''(z)=-2(u'(z))^2<0$. Differentiate $N=-cv'$ once there to obtain the third-derivative formula.

At a common critical point $u''(z)=-1/a(z)\ne0$. The equation for $v$ and its first derivative give $v''(z)=v^{(3)}(z)=0$; the second derivative gives $v^{(4)}(z)=-4u''(z)^2$. Differentiating $N=-cv'$ three times at $z$ now leaves just $-c(z)v^{(4)}(z)$ on the right; on the left $(2(u')^2)^{(3)}(z)=12u''(z)u^{(3)}(z)$. This yields the fifth-derivative formula and proves the necessity of the vanishing conditions.

Conversely, for data passing the three tests, both numerator and denominator in $c=-N/v'$ factor smoothly by $(x-z)^k$ near $z$ by Taylor's formula with integral remainder, and the remaining denominator is nonzero there. This defines the unique smooth extension. Condition 3 makes the stated $a$ smooth and strictly positive even at the endpoints, and $b=ac$ smooth. Then $Lu=-1$ and $Lv=-2a(u')^2$ everywhere by continuity, so $Lw=L(v+u^2)=-2u$. The endpoints are zero for both $u$ and $w$. A solution of $Lf=0$ with these homogeneous Dirichlet conditions is zero, since $pf'$ is constant and $\int_l^r p^{-1}>0$. Successive uniqueness of these two Dirichlet problems and the forward calculation identify the proposed data with the actual cooling integrals. Thus no untested positivity or consistency requirement remains.
- [Extension lemma for smooth functions](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): for the instability take $I=(-1,1)$, $u=1-x^2$ and $v_0=2(1-x^4)/3$, generated by $a_0=1/2,b_0=0$ by the two Dirichlet equations. Fix a smooth cutoff $\chi$ supported inside $(-1,1)$ and equal to one near zero. Take $\eta>0$ fixed and small, $0<\delta<1$, and propose $v_\delta=v_0+\eta x^5\chi(x/\delta)$, $w_\delta=v_\delta+u^2$. Writing $y=x/\delta$ gives

$$v_\delta'=x^3[-8/3+\eta\delta(5y\chi+y^2\chi')],\qquad v_\delta''+2(u')^2=\eta x^3(20\chi+10y\chi'+y^2\chi'').$$

Here the cutoff and its derivatives are evaluated at $y$. Choose $\eta$ small enough that the bracket in $v_\delta'$ stays below $-2$ for every $y$ and every $\delta$; then $c_\delta$ after cancellation is bounded by a constant times $\eta$ and vanishes outside $|x|<\delta$. Shrinking $\eta$ further makes $|x c_\delta|\le1/2$. The range test applies: $a_\delta=1/(2+2x c_\delta)$ lies between $1/3$ and $1$, and $b_\delta=a_\delta c_\delta$ is uniformly bounded. At zero the cubic cancellation gives $c_\delta(0)=15\eta/2$ and $b_\delta(0)=15\eta/4$, independent of $\delta$. Yet $v_\delta-v_0=\eta\delta^5 [y^5\chi(y)]$, whose derivatives of order $j\le4$ are bounded by constants times $\eta\delta^{5-j}$. The two actual records $(u,w_\delta)$ converge in $C^4$ to $(u,w_0)$, while the drifts do not converge even at zero. In fact the values and derivatives through order four of the perturbed and reference second profiles at zero agree, as does the entire first profile. This establishes the information loss at the common maximum, without asserting a stability bound under stronger a priori coefficient constraints.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), §9.1, (9.1)–(9.2), printed p. 217, for the weighted Sturm–Liouville expression and Hilbert space; and [Theorem 3.2, (3.30)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), printed p. 104, for scalar spectral integration. The cooling moment equations for the chosen experiment, range test, coefficient formulas at and away from the critical point, and instability example are deductions here.
