# Circle drift from sliding-interval Dirichlet responses

On an oriented circle of known length $L$, let $a,b$ be real smooth periodic coefficients, $a>0$. Fix a known $0<r<L/2$. For each labeled center $x$, solve $au''+bu'=0$ on the lifted interval $[x-r,x+r]$ with left value zero and right value one, and observe only the midpoint value $P(x)=u(x)$. The experiment moves the interval, not the observation point within one fixed interval. No times or additional response profiles are measured.

If $r/L$ is irrational, $P$ uniquely determines $g=b/a$. It never determines $a$: all generators with the same $g$ are $a(\partial^2+g\partial)$ with arbitrary smooth positive $a$. The reconstruction and smooth-data range test below apply even to irrational fractions with arbitrarily small Fourier denominators. At rational fractions the compatible ratios are parametrized instead by periodic functions on a shorter circle; the zero-mean case has an additional resonance in inversion of the interval integral. No finite list of rational radius fractions suffices for all smooth coefficients, even if the mean of $g$ is prescribed.

There is an exact linearized stability criterion. Set $d=\log((1-P)/P)$ and $\xi_n=2\pi n/L$. For an irrational fraction the inverse of the linearization $g\mapsto d$ at $g=0$ obeys an estimate $\|\delta g\|_{H^s}\le C\|\delta d\|_{H^{s+\ell}}$ on trigonometric polynomials, for any fixed real $s,\ell$, if and only if

$$\sup_{n\ge1}\frac{n^{2-\ell}}{\sin^2(\pi n r/L)}<\infty.$$

Thus exact uniqueness does not imply a finite derivative loss in Sobolev norms. The estimate is for the linearization, not a nonlinear stability assertion.

## Depends on

- [Regular Sturm–Liouville equation](regular-equation.md): on each lifted interval, multiplication by a positive integrating factor puts the zero-parameter equation into the regular form $(p_0 u')'=0$, with $p_0'/p_0=g$. This factor need not be periodic even though the differential equation and all the observations are. A useful unknown is its reciprocal, the positive scale density $v$, characterized up to a constant factor by $v'/v=-g$. Write $v(x)=e^{kx}f(x)$ with $f>0$ smooth periodic and $k=-L^{-1}\int_0^L g(x)\,dx$. All coefficients and reconstructions below use the original oriented spatial coordinate.

## Proof depends on

- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): first integrate the differential equation: every solution has derivative a constant times $v$, so $P=W(x-r)/(W(x-r)+W(x))$, where $W(x)=\int_x^{x+r}v(y)\,dy$. Both integrals are strictly positive. Indeed $1$ and $y\mapsto\int_{x-r}^y v(t)\,dt$ form a fundamental pair on the lifted interval; their endpoint-value determinant is $W(x-r)+W(x)>0$. Thus the boundary conditions $0,1$ always select a unique solution. Write $W(x)=e^{kx}w(x)$, $w=J_kf$, with

$$J_k f(x)=\int_0^r e^{kt} f(x+t)\,dt,\qquad d(x)=kr+\log w(x)-\log w(x-r).$$

Start the test by requiring $P$ to be real smooth periodic and strictly between zero and one. Averaging gives the necessary $k=\operatorname{mean}(d)/r$, and hence the scale multiplier over a whole turn is $e^{kL}$. For the Fourier basis $e^{i\xi_n x}$, set $D=d-kr$ and seek a real periodic $h$ with $h(x)-h(x-r)=D(x)$. Off the resonances $e^{i\xi_n r}=1$, its coefficients must be $D_n/(1-e^{-i\xi_n r})$; **at** the resonances require $D_n=0$. Here and below division off resonances means division only at nonresonant indices. Take zero coefficients at all resonances to obtain $h_0$, and require rapid decay of these prescribed Fourier coefficients (bounded after multiplication by any power of $1+|n|$). Reality follows by conjugate symmetry. Necessity follows by differentiating smooth Fourier series or integration by parts; sufficiency follows by absolute convergence of every differentiated series and Fourier uniqueness. Thus all possible positive $w$ are $e^{h_0}m$, where $m$ is smooth positive, $L$-periodic and invariant under translation by $r$. An overall positive factor has no effect on $g$.

On $e^{i\xi_n x}$ the multiplier of $J_k$ is $j_n=(e^{(k+i\xi_n)r}-1)/(k+i\xi_n)$, interpreted as $r$ at $k=\xi_n=0$. For **irrational** $r/L$ the preceding freedom $m$ is just a constant by Fourier uniqueness. Use $m=1$, divide every coefficient of $w$ by $j_n$ (none is zero), require rapid decay again, and require the resulting real smooth $f$ to be strictly positive everywhere. These conditions are sufficient: the Fourier identities give $J_k f=w$, and $g=-k-f'/f$ now reproduces the measured $P$. They are necessary by the forward construction, and a constant rescaling of $f$ does not change $g$. No lower bound on the arithmetic denominators was assumed.

For **rational** $r/L=m_0/q$ in lowest terms set $T f(x)=f(x+r)$ and $\Pi=q^{-1}\sum_{i=0}^{q-1}T^i$. Invariance under $T$ is exactly $L/q$-periodicity. The smooth cohomological equation above is solvable exactly when $\Pi D=0$: off the resonances its denominators take only finitely many nonzero values. Put $w_0=e^{h_0}$. The following tests and parameterizations contain no small-divisor limits.

**Rational, $k\ne0$.** Let $t=e^{kr}$ and define

$$H=(tT-I)^{-1}w_0=\frac{\sum_{i=0}^{q-1}t^i T^i w_0}{t^q-1}.$$

The formula follows by a finite geometric sum, and $H$ has the sign of $k$. All candidates are given by a smooth real $L/q$-periodic $s$ with $w=e^s w_0$. Differentiating the moving integral gives $(\partial+k)J_k f=(tT-I)f$. Since $e^s$ commutes as a multiplier with $T$, the unique preimage is

$$ f=e^s H\,(k+s'+H'/H).$$

Indeed it satisfies the differentiated equation, and $\partial+k$ has zero periodic kernel for real $k\ne0$. This gives every positive partner by taking precisely the $s$ that make $f>0$, then setting $g=-k-f'/f$. More explicitly, put $U=-k-H'/H$. For $k>0$, $s'$ must exceed $\max_{0\le i<q}T^i U$ everywhere, which is possible exactly when that maximum function has negative mean. For $k<0$, $s'$ must be less than $\min_{0\le i<q}T^i U$, possible exactly when that minimum function has positive mean. The extrema are continuous on the short circle. A strict bound for a derivative of mean zero necessitates the asserted sign. Conversely let $B$ denote the required maximum or minimum and $m$ its mean on the short circle. By [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../harmonic-analysis/fourier-series/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md), choose a real trigonometric Fejér mean $B_N$ with $\|B_N-B\|_\infty<|m|/2$. It preserves the constant Fourier coefficient. Hence $s'=B_N-m$ is smooth of mean zero, strictly above $B$ if $m<0$ and strictly below it if $m>0$. Its primitive is periodic. Thus existence itself can be checked before choosing the partner.

**Rational, $k=0$.** Normalize $f$ to have mean one. Necessarily $\Pi w=r$, since the $q$ translated intervals of length $m_0L/q$ together cover the circle $m_0$ times. Hence there is a single candidate $w=r w_0/(\Pi w_0)$. It is indeed of the allowed form and has no nonzero resonant Fourier coefficients. The multiplier $j_n$ now vanishes exactly at nonzero multiples of $q$. Set $f_{0,0}=1$, set the nonzero resonant coefficients of $f_0$ to zero, and at every other index take $f_{0,n}=w_n/j_n$. This is smooth, since off resonance $|1/j_n|=O(1+|n|)$. Every solution is $f=f_0+z$ with $z$ real smooth, $L/q$-periodic of mean zero. Positivity requires $z> -\min_{0\le i<q}T^i f_0$ everywhere. By the same smoothing and mean-subtraction argument, such a $z$ exists exactly when the orbit minimum of $f_0$ has positive mean. All corresponding ratios are $-f'/f$. This separates loss of information in the shift difference from loss at the nonzero resonances of the box integral.

**Several radii and stability.** For finitely many rational fractions with denominators dividing $Q$, take any $k\in\mathbb R$ and any smooth strictly positive $L/Q$-periodic $f$. Then $J_k f$ has every one of these radii as a period (with the corresponding upper integration limit). Each measured log odds is the constant $kr$ independently of $f$. Constant and nonconstant choices give distinct smooth $g$ of the same mean $-k$, proving the finite-list failure.

Finally perturb $g$ about zero. For a real mean-zero Fourier perturbation the first-order periodic variation of $\log v$ is the negative primitive of $\delta g$, up to an irrelevant constant. The first variation of $\log w$ is the forward box average of that primitive, and $d$ takes its backward shift difference. These differentiations follow from the displayed positive integrals by differentiating under the integral at zero. Hence on index $n\ne0$ the multiplier from $\delta g$ to $\delta d$ is

$$-\frac{1}{i\xi_n}\,\frac{e^{i\xi_n r}-1}{i\xi_n r}(1-e^{-i\xi_n r})=-\frac{4\sin^2(\pi n r/L)}{r\xi_n^2}.$$

A constant drift perturbation has multiplier $-r$ by the constant-odds formula. Applying the Sobolev weights $(1+\xi_n^2)^{s/2}$ and Parseval gives the stated supremum criterion; necessity already follows by testing one cosine at a time. In particular if $r/L$ admits rational approximations with errors smaller than every fixed inverse power of their denominators along a sequence, no finite $\ell$ works, although the irrational nonlinear reconstruction is still unique.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=249), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.A, (6.A.1)–(6.A.3), printed p. 239, for the linear second-order equation, fundamental solutions and Wronskian; (6.A.12)–(6.A.14), printed pp. 240–241, for the two-endpoint conditions and the determinant criterion for unique solvability of the homogeneous equation with prescribed Dirichlet values. The sliding midpoint observation, recovery and partner tests, rational aliases and Sobolev criterion are deductions here.
