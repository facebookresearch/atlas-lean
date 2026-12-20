# Wave speed and initial velocity from a spherical patch

Fix $0<a<R$. In $\mathbb R^3$ a free wave satisfies $u_{tt}=c^2\Delta u$, $u(\cdot,0)=0$, $u_t(\cdot,0)=h$, where the constant $c>0$ is unknown and $h\in C_c^\infty(B_a(0);\mathbb R)$ is nonzero. The data are the exact signed displacements $u(R\omega,t)$ for every $t>0$ and every $\omega$ in a known nonempty relatively open subset of $S^2$. The onset of the clock, sphere center, radii and angular coordinates are known. Neither radial symmetry, nonnegative velocity nor nonzero total mass is required.

These data determine **both $c$ and $h$**. First continue the *time Laplace transforms* of the traces across the observation sphere and recover the full-sphere traces; angular analyticity of the instantaneous wave is not required. Choose a real orthonormal spherical-harmonic basis relative to ordinary solid angle $d\omega$, of total mass $4\pi$. For one basis function $Y$ of degree $l$ put

$$H(r)=\int_{S^2} h(r\nu)Y(\nu)\,d\nu,\qquad U(t)=\int_{S^2} u(R\omega,t)Y(\omega)\,d\omega.$$

A channel $U$ vanishes identically exactly when $H$ does. For any nonzero channel write $r_* = \sup\operatorname{supp}H$ on the radial half-line. The first and last times in the closed support of $U$ are precisely

$$t_-=(R-r_*)/c,\qquad t_+=(R+r_*)/c.$$

Thus **any one nonzero channel** of the continued data gives $c=2R/(t_-+t_+)$ and its own outer source radius $r_*=c(t_+-t_-)/2$. Other angular channels can have different outer radii but the same time midpoint. This is a statement about support endpoints, not about nonvanishing at the endpoints or throughout the intervening interval. Once $c$ is known, a radial Volterra equation recovers each $H$ from either the early or late half of its trace. A conditional bound for this last step is given below; it is not a stability bound on continuation from the patch or on the extraction of a support endpoint.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md): the speed-one problem with $n=3$, $f=0$, $g$ a velocity; with $s=ct$, $u$ solves $u_{tt}=c^2\Delta u$ with velocity $h$ exactly when $v(x,s)=u(x,s/c)$ solves the speed-one problem with velocity $h/c$.
- [Spherical harmonics on the round sphere](../../../../harmonic-analysis/spherical-harmonics/README.md): the degree-$l$ basis functions $Y$ defining the channels $H$ and $U$ (here normalized for solid angle rather than for the probability measure).

## Proof depends on

- [Spherical mean](spherical-mean.md): the spherical mean averages over directions on the unit sphere, with total weight one. The spherical-harmonic coefficients above instead use the ordinary solid angle and basis functions of $L^2$ norm one. The centers at which the wave is observed are $R\omega$; the radial coordinate $r$ for the source is measured about the origin, not about a receiver.
- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md): the zero-displacement solution at speed $c$ is $u(x,t)=t M_{ct}h(x)$, by time rescaling the unit-speed formula (the initial velocity in rescaled time is $h/c$). Equivalently, for $t>0$ this is the surface integral of $h$ on $|x-y|=ct$ divided by $4\pi c^2 t$. Consequently every trace on the observation sphere is smooth and vanishes outside $[(R-a)/c,(R+a)/c]$.

We compute its angular channel without any sign assumption. Let $P_l$ be the Legendre polynomial normalized by $P_l(1)=1$. The average of $Y(\omega)$ over the azimuth about a fixed axis $\nu$, at $\omega\cdot\nu=v$, is $P_l(v)Y(\nu)$. To see this, take the homogeneous harmonic polynomial of degree $l$ whose restriction is $Y$. Averaging it over rotations fixing the axis yields another such polynomial, now axisymmetric. On the unit sphere it is a polynomial in $v$: terms in the perpendicular coordinates average to powers of their squared radius $1-v^2$. Its angular eigenvalue equation is $((1-v^2)y')'+l(l+1)y=0$, from the polar expression for the Laplacian. Its polynomial solutions form a one-dimensional space (comparing powers fixes lower coefficients from the leading one). Evaluating at the pole gives the normalization, including a zero average if $Y(\nu)=0$. Also $P_l(-1)=(-1)^l$ by homogeneity.

For a smooth time test function $\varphi$ compactly supported in $t>0$, integration of the surface formula in radial coordinates about $x$ gives

$$\int_0^\infty \varphi(t)u(x,t)\,dt=\frac{1}{4\pi c^2}\int_{\mathbb R^3}\frac{\varphi(|x-y|/c)}{|x-y|}\,h(y)\,dy.$$

Set $x=R\omega$, $y=r\nu$ and integrate against $Y(\omega)d\omega$. In the azimuthal average put $d=|R\omega-r\nu|=\sqrt{R^2+r^2-2Rrv}$. Solid angle after the average is $2\pi\,dv$, and $|dv|=d\,dd/(Rr)$ for $r>0$. As $d$ ranges from $R-r$ to $R+r$, set $d=ct$; this proves

$$U(t)=\frac{1}{2Rc}\int_{|R-ct|}^{a}rH(r)P_l\!\left(\frac{R^2+r^2-c^2t^2}{2Rr}\right)dr.$$

Read this as zero if the lower limit exceeds $a$. The changes of variables used compactly supported integrable functions and the gap $R-a>0$; equality from testing extends to the two open time branches by continuity. The value at $t=R/c$ follows by continuity as well, since the polynomial is bounded on $[-1,1]$ and the single point $r=0$ has no weight.

With $0<s\le a$ put $F_\pm(s)=2Rc\,U((R\pm s)/c)$, $g(r)=rH(r)$ and $K_\pm(s,r)=P_l((R^2+r^2-(R\pm s)^2)/(2Rr))$. Each branch satisfies $F_\pm(s)=\int_s^a K_\pm(s,r)g(r)\,dr$. Its diagonal $d_\pm=K_\pm(s,s)=P_l(\mp1)$ has absolute value one, on the late as well as the early branch. For $0<\eta<a$ differentiation on $\eta\le s\le a$ gives

$$g(s)=-F_\pm'(s)/d_\pm+\int_s^a (\partial_s K_\pm(s,r)/d_\pm)g(r)\,dr.$$

On that triangle the integral kernel is bounded in modulus by $B=(R+a)\max_{[-1,1]}|P_l'|/(R\eta)$. Its $k$-fold Volterra iterate has supremum operator norm at most $B^k(a-\eta)^k/k!$, by ordered integration. Hence the successive-substitution series converges, solves the equation uniquely, and for two continued channels at the same calibrated speed gives

$$\|H_1-H_2\|_{L^\infty[\eta,a]}\le\eta^{-1}e^{B(a-\eta)}\|F_{\pm,1}'-F_{\pm,2}'\|_{L^\infty[\eta,a]}.$$

In particular on any such outer shell $F_\pm$ vanishes identically if and only if $H$ vanishes there: use the integral representation in one direction and the homogeneous differentiated equation in the other. For nonzero $H$, smoothness gives $0<r_*\le a$. The trace is zero before $(R-r_*)/c$ and after $(R+r_*)/c$ by the integral representation. If the first support time were strictly later, the early branch would vanish on an entire outer shell $[r_*-\epsilon,a]$ for some $0<\epsilon<r_*$, a contradiction. The late branch gives the same contradiction if the last support time were earlier. This excludes cancellations that a bare finite-propagation argument could not exclude. Letting $\eta$ decrease recovers the channel at every positive radius. Spherical harmonics are complete on $S^2$ (polynomial restrictions are dense and decompose into spherical harmonics), so some channel must be nonzero for $h\ne0$. Reconstruction of all the radial coefficients determines the smooth initial velocity, including its value at zero by continuity.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md): to justify the patch step, take $\varphi(t)=e^{-pt}$, $p>0$, in the time integral above, using compact time support at the receivers. The transformed record equals

$$\frac1{4\pi c^2}\int_{|y|\le a} h(y)\frac{e^{-p|R\omega-y|/c}}{|R\omega-y|}\,dy.$$

For each $p$ this is real analytic in the angular variables. Indeed in any real-analytic sphere chart, complexify its two local coordinates. The squared distance, extended by the bilinear dot product without conjugation, is holomorphic there. At the real chart center it is at least $(R-a)^2$ for every source point. On a common complex neighborhood it stays in the right half-plane by uniform continuity over $|y|\le a$. The positive square-root branch and its reciprocal are holomorphic and bounded on a smaller neighborhood, uniformly in $y$, so integration preserves holomorphy. Unknown $c$ is no obstacle: every competing model has this analyticity property. By the real-analytic identity theorem on the connected sphere, each exact transformed trace on the open patch has at most one extension, and existence is supplied by the assumed model. Thus the transforms at every receiver are determined. At each receiver the time trace defines a finite signed measure $u(R\omega,t)dt$; take positive integers $p$ and also the limit $p\downarrow0$ for its mass. Uniqueness of Laplace moments applied to positive and negative parts fixes this measure and hence the continuous trace for every $t$. This argument neither continues the untransformed trace in angle nor asserts that the continuation algorithm is well conditioned.

A great circle alone does not have the same property. Choose a nonzero smooth bump velocity supported in $B_a$ and odd across the plane of that circle, for instance a normal coordinate times a smooth radial cutoff. Every propagation sphere centered in the plane is reflection invariant and its integral of the odd velocity vanishes. The entire measured trace there is zero for every $c>0$, even though the source is not. The nonzero-source assumption also cannot be removed when identifying speed.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=291), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.1, (9.1.1)–(9.1.4), printed p. 281, for the three-dimensional wave Cauchy problem and the spherical surface formula for zero displacement and forcing; §9.1.3, printed pp. 284–285, for its spherical-mean formulation. The Laplace continuation, support endpoints and speed identification, radial inversion and outer-shell bound, and great-circle obstruction are deductions here.
