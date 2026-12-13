# Stabilization time for extrema of circle heat flow

Let $u(t,x)$ be heat evolution with unit diffusivity on the circle of length $2\pi$, starting from a Borel probability measure $\mu$ (atoms allowed). Write $a_j=\int e^{-ijx}\,d\mu(x)$. Fix $m\ge1$ and $0<\delta\le1$, and assume $a_j=0$ for $1\le j<m$ and $|a_m|=\delta$. The constant mode does not count. Call a profile *settled* if its only critical points are $m$ maxima and $m$ minima, all nondegenerate. Define $T_m(\delta)$ to be the infimum of the times $T\ge0$ for which **every** such $\mu$ is settled at **every** $t>T$.

For fixed $m$, the sharp worst-case settling time as $\delta\downarrow0$ is

$$T_m(\delta)=\frac{\log(1/\delta)+2\log((m+1)/m)}{2m+1}+O_m(\delta).$$

The bounded-error constant and the smallness threshold depend only on $m$, not on the initial measure or its higher harmonics. In fact if $t_0$ is the displayed main term, $t_0-\delta\le T_m(\delta)\le t_0+\delta$ for all sufficiently small $\delta$ depending on $m$. For $m=1$ the time to one simple peak and one simple trough is therefore $\tfrac13\log(4/\delta)+O(\delta)$. The assertion does not say every initial measure needs this long.

**Certificate for one record.** If at some $t>0$

$$\sum_{j>m} j^2 |a_j| e^{-(j^2-m^2)t}<m^2\delta,$$

then the profile has settled by $t$ and stays settled. Replacing all unknown $|a_j|$ in the tail by one gives a uniform sufficient test. The second derivative, not just the first-derivative amplitude, matters: for two harmonics $\cos(mx)+b\cos((m+1)x-\phi)$ with $b\ge0$, the smallest amplitude permitting a degenerate critical point for *some* relative phase is exactly $m^2/(m+1)^2$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](t.md): critical points are counted on the circle, so $0$ and $2\pi$ are the same point. Nondegenerate means $u_x=0$ and $u_{xx}\ne0$. Distinct simple zeros of the derivative around a circle give alternating maxima and minima.

## Proof depends on

- [Fourier coefficients of a measure on the circle](../fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md): our negative-exponent coefficient equals the linked positive-exponent convention at index $-j$. Relative to normalized arclength $dx/(2\pi)$ the positive-time heat density is

$$u(t,x)=1+2\operatorname{Re}\sum_{j\ge m}a_j e^{-j^2t}e^{ijx}.$$

For a mode $T(t)e^{ijx}$, substitution into $u_t=u_{xx}$ gives $T'=-j^2T$ and hence the factor $e^{-j^2t}$. The coefficient of that mode at time zero is $a_j$. Conversely $|a_j|\le1$ gives absolute locally uniform convergence at positive times after any finite number of spatial and temporal differentiations. Let $G_t(y)=(4\pi t)^{-1/2}\exp(-y^2/(4t))$. Relative to $dx/(2\pi)$ the circular kernel is $K_t(x)=2\pi\sum_{l\in\mathbb Z}G_t(x+2\pi l)$, positive with mass one. Integrating against $e^{-ijx}$ unfolds the periodization to the line, and the [Fourier transform of a Gaussian on a real inner product space](../../time-frequency-representations/gaussian-fourier-transform.md) at frequency $j/(2\pi)$ gives $e^{-j^2t}$. Thus $\int K_t(x-y)\,d\mu(y)$ has the displayed coefficients. Its measure initial trace follows first on characters and then on continuous tests by [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md) and mass one. Thus the Fourier calculation does not require a bounded initial density.

Rotate $x$ so $a_m$ is positive. Subtract the constant and divide by $2\delta e^{-m^2 t}$; neither operation changes critical points. In this normalization the leading term is $\cos(mx)$. For a test profile $v$ consider the two-vector $(v'/m,v''/m^2)$. The leading term has vector length one at every $x$. A single harmonic of index $j>m$ and amplitude $A$ contributes length at most $A j^2/m^2$: square the length and use $j/m\le j^2/m^2$ on the sine component. By the triangle inequality the certificate makes the entire tail vector shorter than one, uniformly in $x$. The same bound holds with the tail multiplied by any $s\in[0,1]$, so throughout this deformation the derivative and second derivative never vanish simultaneously.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/implicit-function-theorem.md): at a simple zero the derivative-zero equation continues uniquely in the deformation parameter. At any fixed parameter there are finitely many zeros: isolated simple zeros cannot accumulate on the compact circle. Away from small disjoint neighborhoods of them the derivative is uniformly bounded away from zero, so continuity forbids extra zeros for nearby parameters. Thus the count is locally constant, hence constant on $[0,1]$, and equals $2m$ at the leading cosine. The tail sum in the certificate only decreases with time. This proves the all-future test without assuming a separate zero-number theorem.

**The two-harmonic threshold.** Set $n=m+1$. For a degenerate critical point of $\cos(mx)+b\cos(nx-\phi)$ at $x$, the pair of equations is exactly

$$ b\sin(nx-\phi)=-(m/n)\sin(mx),\qquad b\cos(nx-\phi)=-(m/n)^2\cos(mx).$$

They also parameterize the entire degeneracy locus: for each $x$ take the Euclidean length of the right-hand pair as $b$, and use its angle to determine $\phi$ modulo $2\pi$. The least such length is $b_*=(m/n)^2$, attained when $\sin(mx)=0$ with the indicated opposite cosine signs. Below $b_*$ the count is $2m$ for every phase. For the extremal phase consider $v_b=\cos(mx)-b\cos(nx)$. At $b=b_*$ a degeneracy requires both sines zero and equal cosine signs. Coprimality of $m,n$ leaves $0,\pi$ as the simultaneous sine zeros modulo $2\pi$, and their cosines disagree at $\pi$. Thus only zero is degenerate. There $v''_{b_*}(0)=0$ and $v^{(4)}_{b_*}(0)=m^4-b_*n^4<0$. The derivative has a triple zero with negative cubic coefficient. All other zeros are simple, and there are exactly $2m-1$ of them. To justify the last count, for $b$ just below $b_*$ the derivative has only the zero at zero in a fixed small symmetric neighborhood: $v_b'(x)/x=-m^2+bn^2+(m^4-bn^4)x^2/6+O_m(x^4)$ uniformly there, with the quadratic coefficient strictly negative. On the complement the simple zeros persist and no others appear. The known count from below gives the claim. Just above $b_*$ the curvature at zero becomes positive, whereas at fixed sufficiently small $\pm\eta$ the derivative retains its positive sign on the left and negative sign on the right. Consequently there are extra critical points on each side of zero, in addition to zero and the $2m-1$ persisting ones. This establishes an actual bifurcation at the sharp phase-uniform threshold.

**Uniform upper bound.** Write $k=n^2-m^2=2m+1$ and $t_0=k^{-1}\log(n^2/(m^2\delta))$. For $t=t_0+\delta$, the $n$ term of the uniform certificate, divided by $m^2\delta$, is $e^{-k\delta}$. The remaining terms are $O_m(\delta^{(2m+3)/(2m+1)})=o_m(\delta)$ in that normalization. More generally for $|t-t_0|\le\delta$ and $\delta$ small enough that $t\ge1$, for each fixed nonnegative integer $s$ one has

$$\delta^{-1}\sum_{j\ge m+2} j^s e^{-(j^2-m^2)t}\ \le\ C_{m,s}\,\delta^{(2m+3)/(2m+1)}.$$

Factor out $e^{-((m+2)^2-m^2)t}$ and sum $j^s e^{-(j^2-(m+2)^2)}$; then substitute $t_0$ in the factored term, absorbing the bounded variation over $|t-t_0|\le\delta$. Since $1-e^{-k\delta}=k\delta+O_m(\delta^2)$, the strict certificate holds uniformly for all profiles at $t_0+\delta$ and thereafter.

**A matching probability input.** Put mass $\delta$ uniformly on the $m$-th roots of unity, and mass $1-\delta$ uniformly on the $n$-th roots rotated by $\pi/n$. The Fourier coefficients are real by reflection symmetry. Summing roots of unity shows $a_1=\cdots=a_{m-1}=0$, $a_m=\delta$ and $a_n=-1+\gamma_m\delta$, where $\gamma_m=1+\mathbf1_{\{m=1\}}$. In particular when $m=1$ the first polygon is one atom and contributes to the second harmonic too. At $t=t_0-\delta$ the normalized profile is $v_b$ plus the tail starting at $m+2$, with $b=b_*(1-\gamma_m\delta)e^{k\delta}$. The tail estimate above makes its $C^2$ norm $o_m(\delta)$. Therefore the full normalized curvature at zero is

$$m^2\big[(1-\gamma_m\delta)e^{k\delta}-1\big]+o_m(\delta)=m^2(k-\gamma_m)\delta+o_m(\delta)>0.$$

The function is even, so zero remains a critical point. Its derivative is negative just to the left of zero and positive just to the right. At $\pm\eta$ the signs are instead positive and negative, by uniform convergence to $v_{b_*}'$. There is at least one additional derivative zero in each intervening open interval. Meanwhile all $2m-1$ simple zeros of $v_{b_*}'$ away from this neighborhood have disjoint sign-changing neighborhoods and hence yield distinct critical points of the measured profile. Thus there are at least $2m+2$ distinct critical points at $t_0-\delta$; the lower bound does not rely on the sign of curvature at just one point. This proves the claimed two-sided bounds. All smallness choices involve $m$ alone: the upper estimates used only $|a_j|\le1$ and the lower estimates used the explicit polygon weights.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for the complex Fourier series and coefficient conventions; §6.1.1, (6.1.4)–(6.1.5), printed p. 209, for the separated heat-mode decay factor; §6.1.3(c), printed p. 212, for the periodic endpoint conditions. Deriving the separated time equation is posed as an exercise in the “explain, how” instruction immediately after (6.1.4), printed p. 209; the mode substitution above gives the periodic case used here. The all-future criterion, bifurcation analysis, uniform worst-case time and sharpness examples are deductions here.
