# An $H^2$ compatibility condition for Poisson data on a reentrant sector

On the unit circular sector $\Omega=\{0<r<1,\ 0<\theta<\omega\}$, where $\pi<\omega<2\pi$, let $u\in H^1_0(\Omega)$ solve $-\Delta u=f$ for real $f\in L^2(\Omega,r\,dr\,d\theta)$. The boundary condition is zero on **both rays and the circular arc**. Set $\nu=\pi/\omega$ and $e_n(\theta)=\sqrt{2/\omega}\sin(n\nu\theta)$ for $n\ge1$. Define

$$
 S(r,\theta)=(r^\nu-r^2)e_1(\theta),\qquad
 p(r,\theta)=\frac{r^{-\nu}-r^\nu}{2\nu}e_1(\theta),\qquad c(f)=\int_\Omega f p\,dA.
$$

Then $u=c(f)S+v$ with $v\in H^2(\Omega)\cap H^1_0(\Omega)$. This is the unique coefficient making the remainder $H^2$. For an explicit (not claimed sharp) estimate put $A=(2\nu)^2/((2\nu)^2-1)$ and $B=1/(1-\nu^2)$. One may take

$$
 \|v\|_{H^2}\le\big(\nu^{-1}+\nu^{-2}+1+6A+4B+3\sqrt B\big)\|f\|_2,
$$

using the $H^2$ norm with the Frobenius norm of the Euclidean Hessian in its second-derivative term. Thus the compatible sources, for which $u$ itself is $H^2$, form exactly the hyperplane $p^\perp$. The coefficient norm and the distance to this hyperplane are sharp:

$$
 \|c\|=\frac{1}{2\sqrt{1-\nu^2}},\qquad
 \operatorname{dist}_{L^2}(f,p^\perp)=2\sqrt{1-\nu^2}\,|c(f)|.
$$

The unique nearest compatible source is $f-c(f)p/\|p\|_2^2$.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md): $H^1_0$ means the closure of smooth compactly supported functions in the first Sobolev norm. In particular we need not assume that a corner admits a smooth boundary chart.
- [Existence and uniqueness of weak solutions of the Dirichlet problem for Poisson's equation](../exists-unique-weak-solution-poisson.md): the Dirichlet solution is the unique energy solution with $\int_\Omega\nabla u\cdot\nabla w=\int_\Omega f w$ for all $w\in H^1_0(\Omega)$. Nothing in this existence statement assumes second derivatives at the corner.

## Proof depends on

- [Orthonormality of the sine basis on the unit interval](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md): after rescaling the angle, the $e_n$ are orthonormal in ordinary $d\theta$. Write $f_n(r)=\int_0^\omega f(r,\theta)e_n(\theta)d\theta$, and use the same convention for $u_n$. Put $t=-\log r$, $U_n(t)=u_n(e^{-t})$, $h_n(t)=e^{-2t} f_n(e^{-t})$, $F_n(t)=e^t h_n(t)$. The weight $e^{-2t}dt$ is precisely the radial area measure in the new variable.
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): odd reflection across the endpoints of $(0,\omega)$ identifies the sine expansion with the odd Fourier series on the circle of length $2\omega$. Hence $\sum_n\|F_n\|_{L^2(dt)}^2=\|f\|_2^2$. In the coordinates $(t,\theta)$ the Dirichlet energy is the integral of $|u_t|^2+|u_\theta|^2$ (here and below the pulled-back field is evaluated at $r=e^{-t}$). For compactly supported smooth fields, orthogonality, angular integration by parts and Parseval give energy $\sum_n\int_0^\infty(|U_n'|^2+(n\nu)^2|U_n|^2)dt$. The same identity follows on $H^1_0$ by its defining approximation. In particular $\|w\|_2\le \nu^{-1}\|\nabla w\|_2$ since $e^{-2t}\le1$. Testing with $u$ gives $\|\nabla u\|_2\le\nu^{-1}\|f\|_2$ and $\|u\|_2\le\nu^{-2}\|f\|_2$.

Testing against $e_n(\theta)$ times a compactly supported smooth function of $t$ yields $-U_n''+a^2 U_n=h_n$ on $t>0$, with $a=n\nu$. The angular test is allowed by cutting it off near its two simple endpoint zeros and passing in $H^1$. Each $U_n$ has finite half-line $H^1$ norm and $U_n(0)=0$, by the energy approximation from functions vanishing near $r=1$. For $t,s>0$ its kernel is

$$
 K_a(t,s)=\frac{e^{-a|t-s|}-e^{-a(t+s)}}{2a},\qquad U_n(t)=\int_0^\infty K_a(t,s)h_n(s)\,ds.
$$

Indeed the kernel vanishes at $t=0$, solves the homogeneous ODE away from $s$, and has first-derivative jump $-1$ at $s$. For smooth compact sources, integration by parts gives the equation. The kernel and its first derivative are bounded in absolute value by $e^{-a|t-s|}/(2a)$ and $e^{-a|t-s|}$ respectively, so the integral extends continuously from $L^2$ to $H^1$ by the convolution bound below. Approximation gives the weak equation and the zero trace for every $h_n$. The only homogeneous finite-energy solution with zero trace is zero: its two branches are $e^{at}$ and $e^{-at}$, of which the growing branch is excluded and the zero trace then excludes the other.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): we use the $L^1$-kernel bound on $L^2$: if an integral is dominated by convolution of $|g|$ against a nonnegative $k$ on the line, its squared magnitude is bounded by $\|k\|_1(k*|g|^2)$ by Cauchy–Schwarz. Integration and exchange of the nonnegative integrals give the operator norm bound $\|k\|_1$. Extend inputs by zero for half-line estimates. For $n\ge2$ we have $a\ge2\nu>1$. Multiplication of the kernel estimates by $e^{t-s}$ uses the majorant $e^z e^{-a|z|}$ at $z=t-s$, whose integral is $2a/(a^2-1)$. Consequently, with all norms here in $dt$,

$$
 a^2\|e^t U_n\|_2\le A\|F_n\|_2,\qquad a\|e^t U_n'\|_2\le2A\|F_n\|_2,\qquad \|e^t U_n''\|_2\le(1+A)\|F_n\|_2.
$$

The last estimate uses the ODE; $a^2/(a^2-1)\le A$ on this entire frequency range. No step divides by a difference of forcing and homogeneous exponents, so resonant sources are included.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for $a=\nu<1$ take the decaying homogeneous term out of the Green integral. Its coefficient is

$$
 c=\frac{1}{2\nu}\int_0^\infty(e^{\nu s}-e^{-\nu s})h_1(s)\,ds=c(f).
$$

The coefficient integral is absolutely convergent by Cauchy–Schwarz against $F_1$, because $e^{-(1-\nu)s}$ is square integrable. Changing back to $r$ gives the stated pairing. Splitting the kernel integral at $s=t$ gives the exact remainder $R=U_1-ce^{-\nu t}$:

$$
 R(t)=-\frac1\nu\int_t^\infty\sinh(\nu(s-t))h_1(s)\,ds,\qquad
 R'(t)=\int_t^\infty\cosh(\nu(s-t))h_1(s)\,ds.
$$

These identities hold weakly for $L^2$ data by smooth approximation using the following bounds. With the weight $e^t$ the two kernels have absolute integrals $\int_0^\infty e^{-z}\sinh(\nu z)dz/\nu=B$ and $\int_0^\infty e^{-z}\cosh(\nu z)dz=B$. Hence each of $\|e^t R\|_2$ and $\|e^t R'\|_2$ is at most $B\|F_1\|_2$. The ODE yields the same bound for $\|e^t R''\|_2$ since $1+\nu^2B=B$.
- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): to convert these estimates to Euclidean $H^2$, for one mode $U(t)e_n(\theta)$ the radial-radial, radial-tangential and tangential-tangential entries of the Cartesian Hessian in the rotating orthonormal polar frame are respectively

$$
 r^{-2}(U''+U')e_n,\qquad -r^{-2}(U'+U)e_n',\qquad -r^{-2}(a^2U+U')e_n.
$$

Indeed the frame derivatives give $u_{rr}$, $u_{r\theta}/r-u_\theta/r^2$ and $u_{\theta\theta}/r^2+u_r/r$ respectively. Squaring and integrating changes $r^{-2}$ to the weight $e^t$ on the mode amplitude in its $L^2(dt)$ norm. The angular sines and, separately, their differentiated cosines are orthogonal, with $\|e_n'\|_2=a$. For $n\ge2$ the three Hessian entry norms are therefore bounded by $(1+3A,3A,3A)\|F_n\|_2$, using $a>1$. Count the mixed entry twice in the squared norm: the resulting bound is at most $(1+6A)\|F_n\|_2$. For $R e_1$ each entry is at most $2B\|F_1\|_2$, and the corresponding Frobenius bound is $4B\|F_1\|_2$. These formulas hold first on compact subregions with $r>0$ by the mode ODE. Since the estimates cover the whole sector and the vertex is not an interior point, these are also global bounds on the distributional derivatives. Orthogonality and the square-summable $\|F_n\|_2$ bound each higher-mode tail in Hessian norm; the energy identity gives convergence in $H^1$. Completeness now gives $u-cr^\nu e_1\in H^2$, with Hessian norm bounded by $(1+6A+4B)\|f\|_2$.

To restore zero outer trace add $cr^2e_1$ to this remainder. Direct differentiation gives $\|D^2(r^2e_1)\|_2^2=[4+2\nu^2+(2-\nu^2)^2]/2\le4$. For $b>0$, $\|r^b e_1\|_2^2=1/(2b+2)$ and $\|\nabla(r^b e_1)\|_2^2=(b^2+\nu^2)/(2b)$; taking $b=\nu,2$ gives $\|S\|_{H^1}\le3$. In strip coordinates $S=(e^{-\nu t}-e^{-2t})e_1$. Cutting off the exponential tail at large $t$, and cutting off near $t=0$ and the two angular endpoints, approximates this product in energy by smooth compactly supported functions. At each finite end the relevant factor vanishes linearly, so a cutoff on a layer of width $\epsilon$ with derivative $O(1/\epsilon)$ has squared derivative-error integral $O(\epsilon)$ there. Thus $S\in H^1_0$. But its radial second derivative contains $\nu(\nu-1)r^{\nu-2} e_1$, not in $L^2(r\,dr\,d\theta)$, so $S\notin H^2$. This proves necessity as well as sufficiency of $c(f)=0$ and uniqueness of the subtracted coefficient.

Finally $\|p\|_2^2=(4\nu^2)^{-1}[(2-2\nu)^{-1}-1+(2+2\nu)^{-1}]=B/4$. The estimated Hessian, the energy bound for $u$, and the estimates on $S$ and $r^2e_1$ give the claimed $H^2$ bound since $5|c(f)|\le (5/2)\sqrt B\|f\|_2$. The coefficient norm is attained on the unit vector $p/\|p\|_2$. Subtracting the orthogonal component of $f$ along $p$ gives the asserted unique closest compatible source, by Pythagoras.

## Related topics

- [Boundary H² regularity for divergence-form elliptic Dirichlet problems](boundary-h2-regularity-for-elliptic-dirichlet.md): the smooth-boundary estimate does not apply at the reentrant vertex; the obstruction here describes what replaces it for this sector.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=242), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.2, (6.5.10)–(6.5.14), printed pp. 232–233, for the sine separation and radial powers for harmonic functions with zero data on the two radial sides (the book prescribes the data on the circular arc). The decomposition for arbitrary square-integrable forcing, uniform higher-mode estimates, compatibility hyperplane, sharp coefficient norm and nearest-source formula are deductions here.
