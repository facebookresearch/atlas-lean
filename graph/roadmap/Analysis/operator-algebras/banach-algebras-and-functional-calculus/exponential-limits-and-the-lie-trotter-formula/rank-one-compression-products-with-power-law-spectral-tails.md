# Rank-one compression products with power-law spectral tails

Let $A$ be self-adjoint on a complex Hilbert space, $v$ a unit vector, $P$ the orthogonal projection onto $\mathbb C v$, and $U(h)=e^{-ihA}$. Let $\mu(B)=\langle v,E_A(B)v\rangle$ be the scalar spectral probability of $v$. Assume that for some $C>0$ and $0<\alpha<2$,

$$
 \lim_{r\to\infty} r^\alpha\mu\big(\{\lambda:|\lambda|>r\}\big)=C.
$$

No balance between the two tails, density of the measure, or differentiability of the orbit of $v$ is required. For a partition $0=t_0<t_1<\cdots<t_m=T$ of a fixed $T>0$, put $h_j=t_j-t_{j-1}$, $\delta=\max_jh_j$, and set $S=P U(h_m)P\cdots P U(h_1)P$. Then, uniformly over all such partitions as $\delta\downarrow0$,

$$
 -\log\|S\|^2\;\sim\; K_\alpha\sum_{j=1}^m h_j^\alpha,\qquad K_\alpha=\frac{C\pi}{\Gamma(\alpha)\sin(\pi\alpha/2)}.
$$

More precisely, for this fixed spectral measure there is a modulus $\varepsilon(\delta)\to0$ such that the absolute difference between the two sides is at most $\varepsilon(\delta)\sum_j h_j^\alpha$ for all sufficiently small meshes. Neither equal steps nor nested partitions are necessary. The squared norm consequently tends to $0$ if $0<\alpha<1$, to $e^{-\pi C T}$ if $\alpha=1$, and to $1$ if $1<\alpha<2$. These are statements about retained norm, not convergence of the phase of the product.

## Depends on

- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): with inner product linear in the second variable, $\phi(h)=\langle v,U(h)v\rangle=\int e^{-ih\lambda}\,d\mu(\lambda)$. By [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md), $Px=v\langle v,x\rangle$, hence $PU(h)P=\phi(h)P$ and, using $P^2=P$ and $\|P\|=1$, $\|S\|^2=\prod_j|\phi(h_j)|^2$. In particular no expression involving $Av$ is needed.

## Proof depends on

- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): write $X=|\lambda|$ and $F(r)=\mu(X>r)$. There is $M<\infty$ with $F(r)\le M r^{-\alpha}$ for every $r>0$: use the given limit for large $r$ and $F\le1$ elsewhere. For $h>0$ write $\nu_h$ for $h^{-\alpha}$ times the distribution of $hX$ on $(0,\infty)$, omitting a possible atom at zero. For every $0<a<b$, its mass on $(a,b]$ tends to $C(a^{-\alpha}-b^{-\alpha})$, by subtracting the two tails. Hence on $(a,b]$ the integral of any continuous function on $[a,b]$ converges to the integral against $C\alpha y^{-1-\alpha}\,dy$: approximate uniformly by step functions on half-open subintervals and use the common mass bound $M a^{-\alpha}$.

Apply this to $g(y)=1-\cos y$. At the upper end the omitted integral on $(b,\infty)$ is at most $2M b^{-\alpha}$. At the lower end $0\le g(y)\le y^2/2$ and the layer-cake estimate gives

$$
 \int_{(0,a]}g(y)\,d\nu_h(y)\le\int_0^a y\,\nu_h((y,\infty))\,dy\le\frac{M a^{2-\alpha}}{2-\alpha}.
$$

Indeed $y^2\mathbf1_{y\le a}\le\min(y,a)^2$; the distinction between strict and weak tail inequalities does not affect the layer integral. The limiting measure has the same bounds with $C$ in place of $M$. Sending $a\downarrow0$, $b\uparrow\infty$ proves $h^{-\alpha}(1-\operatorname{Re}\phi(h))\to C\alpha\int_0^\infty (1-\cos y)y^{-1-\alpha}\,dy$, also for atomic or one-sided spectral measures.
- [Recurrence of the gamma function](../../../special-functions/gamma-function/gamma-function-recurrence.md): to evaluate the finite integral use Euler’s gamma integral: $y^{-1-\alpha}=\Gamma(1+\alpha)^{-1}\int_0^\infty t^\alpha e^{-ty}\,dt$. The normalization below uses $\Gamma(1+\alpha)=\alpha\Gamma(\alpha)$.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): Tonelli applies to the nonnegative integrand $(1-\cos y)t^\alpha e^{-ty}$. For $t>0$, integrating the exponential and the damped cosine gives $\int_0^\infty e^{-ty}(1-\cos y)\,dy=1/[t(1+t^2)]$. Thus the integral for the real-part limit, before multiplication by $C\alpha$, equals $\Gamma(1+\alpha)^{-1}\int_0^\infty t^{\alpha-1}/(1+t^2)\,dt$.
- [Residue theorem for a simple closed curve](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): put $\beta=\alpha/2$ and $t=e^{x/2}$. The last scalar integral without the gamma factor is half the integral of $e^{\beta x}/(1+e^x)$ over the real line. Integrate this meromorphic function around the positively oriented rectangle with vertices $-R,R,R+2\pi i,-R+2\pi i$. Its sole interior pole is $i\pi$, with residue $-e^{i\pi\beta}$. The vertical integrals tend to zero, bounded by constants times $e^{-\beta R}$ on the left and $e^{-(1-\beta)R}$ on the right. The top integral is the bottom integral multiplied by $-e^{2\pi i\beta}$. Consequently the full real-line integral equals $-2\pi i e^{i\pi\beta}/(1-e^{2\pi i\beta})=\pi/\sin(\pi\beta)$. This gives $1-\operatorname{Re}\phi(h)\sim (K_\alpha/2)h^\alpha$.

The imaginary part need not vanish. For $h\le1/2$, bound its modulus by $\mathbb E\min(hX,1)=h\int_0^{1/h}F(r)\,dr$. Integrating the bound $\min(1,Mr^{-\alpha})$, split at $1$, gives $O(h^\alpha)$ for $\alpha<1$, $O(h(1+|\log h|))$ for $\alpha=1$, and $O(h)$ for $\alpha>1$. In each case its square is $o(h^\alpha)$, using $\alpha<2$ in the last case. Writing $1-|\phi|^2=2(1-\operatorname{Re}\phi)-(1-\operatorname{Re}\phi)^2-(\operatorname{Im}\phi)^2$ therefore gives $1-|\phi(h)|^2\sim K_\alpha h^\alpha$. Since $|\phi(h)|^2\to1$ it is nonzero for sufficiently small $h$, and $-\log|\phi(h)|^2\sim K_\alpha h^\alpha$ by the scalar logarithm limit.

On a sufficiently short interval define $\varepsilon(\delta)=\sup_{0<h\le\delta}|-h^{-\alpha}\log|\phi(h)|^2-K_\alpha|$. The one-step limit proves this supremum tends to zero, without prescribing a universal rate for the tail hypothesis. Summing the one-step errors yields the asserted partition-uniform bound. If $\alpha>1$ then $\sum h_j^\alpha\le T\delta^{\alpha-1}\to0$; for $\alpha<1$ the inequality reverses and its right side tends to infinity. At $\alpha=1$, $\sum h_j=T$ exactly, $\Gamma(1)=1$, and $K_1=\pi C$. Exponentiating in each case proves the trichotomy.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1(i), printed pp. 145–146, for the strongly continuous unitary group. Evaluating the scalar integral with denominator $1+y^2$ is posed as an exercise in Problem 3.36, printed p. 129 (use its parameter $2-α$ for the power in this proof). The spectral-tail asymptotic, the control for asymmetric tails, the partition-uniform product estimate and the three norm limits are deductions here.
