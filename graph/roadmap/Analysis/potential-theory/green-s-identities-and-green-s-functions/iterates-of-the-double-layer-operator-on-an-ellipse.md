# Exact iterates of the double-layer boundary operator on an ellipse

**Sign and boundary convention.** On the ellipse $\Gamma$ parametrized counterclockwise by $z(\theta)=(a\cos\theta,b\sin\theta)$ with $a>b>0$, take the **outward source normal**, the kernel $+(2\pi)^{-1}\log|x-y|$, and **no leading minus sign**. The operator below is the integral *on* the boundary, not an interior or exterior trace with a jump term:

$$
 (Kf)(x)=\frac1{2\pi}\int_\Gamma \frac{(y-x)\cdot\nu_y}{|y-x|^2}f(y)\,ds_y,\qquad x\in\Gamma.
$$

Its diagonal singularity is removable. Identify $f$ with $f(z(\theta))$, let $d\mu=d\theta/(2\pi)$, $\Pi f=\int f\,d\mu$, $Rf(\theta)=f(-\theta)$, and put $q=(a-b)/(a+b)$. With $P_r(u)=(1-r^2)/(1-2r\cos u+r^2)$ and $C_rf(\theta)=\int P_r(\theta-\phi)f(\phi)\,d\mu(\phi)$, for every integer $k\ge1$,

$$
 2K=C_qR,\qquad (2K)^k=C_{q^k}R^k.
$$

Thus even iterates use ordinary Poisson convolution and odd iterates also reflect the argument. On complex $L^2(d\mu)$ the spectrum of $K$ consists of $1/2$ on the constants, $q^n/2$ on $\cos(n\theta)$ and $-q^n/2$ on $\sin(n\theta)$ for $n\ge1$, together with the limit point $0$, which is not an eigenvalue.

On the full space $L^\infty(\Gamma)$ the sharp error after subtracting the **angular** mean is

$$
 \big\|(2K)^k-\Pi\big\|_{\infty\to\infty}=\frac{4}{\pi}\arcsin(q^k).
$$

This is not an estimate with the normalized perimeter average in place of $\Pi$. Bounded measurable inputs attain this norm. On $C(\Gamma)$ the operator norm is the same, but no unit continuous input attains it.

## Depends on

- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md): the linked planar fundamental solution is $-(2\pi)^{-1}\log|x-y|$ for $-\Delta$; the sign in this definition of $K$ is its negative. Keeping the source normal fixed but reversing the logarithmic sign would replace $K$ by $-K$.
- [Green's function and Poisson kernel of a ball](green-and-poisson-kernels-of-a-ball.md): $P_r$ is the unit-disk Poisson kernel expressed relative to probability angle measure. The ellipse parametrization has speed $\sqrt{a^2\sin^2\theta+b^2\cos^2\theta}$ between $b$ and $a$. Hence arclength and angle have the same null sets and the same essential sup norm, though their averages differ.

## Proof depends on

- [Gradient of the free-space fundamental solution](gradient-of-the-free-space-kernel.md): differentiate the chosen logarithm in $y$. With $y=z(\phi)$ one has $\nu_y\,ds_y=(b\cos\phi,a\sin\phi)\,d\phi$. The numerator in the integral relative to $d\mu(\phi)$ becomes $ab(1-\cos(\theta-\phi))$. The squared chord length is

$$
 4\sin^2((\theta-\phi)/2)\big[a^2\sin^2((\theta+\phi)/2)+b^2\cos^2((\theta+\phi)/2)\big].
$$

Cancelling the common factor shows that the kernel of $2K$ relative to $d\mu$ is $ab/[a^2\sin^2((\theta+\phi)/2)+b^2\cos^2((\theta+\phi)/2)]$. This equals $P_q(\theta+\phi)$ on substituting $q=(a-b)/(a+b)$. It extends continuously across $\theta=\phi$; the original density with respect to arclength also does, since the speed never vanishes. Changing variable $\phi\mapsto-\phi$ now gives $2K=C_qR$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): for $0<r<1$ the geometric series gives $P_r(u)=\sum_{n\in\mathbb Z} r^{|n|}e^{inu}$, absolutely and uniformly. By Fubini, circular convolution of $P_r$ and $P_s$ multiplies the coefficients and yields $P_{rs}$. In particular $C_r C_s=C_{rs}$ on bounded data, by absolute integrability, with no assumption of uniform approximation of the data themselves. Evenness of $P_r$ gives $RC_r=C_rR$, and $R^2=I$ then proves the iterate formula.
- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): the kernel maps $e^{in\phi}$ to $q^{|n|}e^{-in\theta}$ for $2K$. Splitting into cosines and sines gives the indicated signs; the constant is fixed by $2K$. These modes form a complete orthogonal basis for angular $L^2$. Away from the closure of the listed eigenvalues, the reciprocal differences from the spectral parameter form a bounded sequence, yielding a bounded diagonal inverse for $K$ minus that parameter. At zero, normalized cosine modes have output norm tending to zero, so no bounded inverse exists; vanishing output forces every coefficient to vanish, so zero is not an eigenvalue. This diagonalization uses angular measure, not self-adjointness in the arclength inner product.
- [The Poisson kernel has average one](../poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md): put $r=q^k$. Each row of $(2K)^k-\Pi$ is a translate or a reflected translate of $H_r=P_r-1$ under $d\mu$, with integral zero. Its $L^1$ norm therefore bounds the sup operator norm and is twice the integral of its positive part. The positive region is exactly $|u|<\alpha$ modulo $2\pi$, where $\alpha=\arccos r\in(0,\pi/2)$. Its uniform mass is $\alpha/\pi$. The substitution $v=\tan(u/2)$ gives its Poisson mass as

$$
 \int_{-\alpha}^{\alpha} P_r(u)\,\frac{du}{2\pi}
 =\frac{2}{\pi}\arctan\!\left(\frac{1+r}{1-r}\tan(\alpha/2)\right)
 =1-\frac{\alpha}{\pi}.
$$

Indeed the substituted integrand before normalization is $2(1-r^2)\,dv/[(1-r)^2+(1+r)^2v^2]$, and $\tan^2(\alpha/2)=(1-r)/(1+r)$. Twice the difference of the two masses is $2-4\alpha/\pi=(4/\pi)\arcsin r$.
- [Integral operator with a continuous kernel](../../operator-theory/integral-and-multiplication/integral-operators-with-continuous-kernels/kernel-operator.md): the continuous kernel maps bounded classes to continuous functions: moving the output point changes the integral by at most the uniform change of the row times $\|f\|_\infty$. Each continuous output has essential supremum equal to its ordinary supremum because every open boundary arc has positive measure. Fix any row and take the sign of that row for the input. It has norm one and gives output equal to the entire row $L^1$ norm at the chosen point. Conversely, for a unit input to attain the bound, some output point must realize equality. After choosing a constant phase, the real part of the row times the input can equal the absolute row integral only if it equals the absolute row almost everywhere. Thus the input is a single unimodular multiple of the sign of this row off its two zeros, up to null sets. The two adjacent open arcs have opposite signs. A continuous function equal almost everywhere to these values must equal them throughout the arcs, contradicting continuity at the sign changes.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): fix a row $H$ of the difference operator and use continuous approximants $f_\eta=H/\max(|H|,\eta)$ for $\eta>0$. They have sup norm at most one. Their integrals against that row converge to $\int|H|\,d\mu$ since the integrands converge pointwise and are bounded by $|H|$. Hence the norm on continuous data equals the sharp bounded-data constant although it is not attained there.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=234), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.4, (6.3.10), printed p. 224, for the elliptic coordinate parametrization; §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the disk Poisson kernel and Fourier series; and §7.2, (7.2.8), printed p. 253, for the planar logarithmic normalization. The boundary operator with the sign stated here, its reflected Poisson identity, spectrum, iterate formulas and sharp sup-norm errors are deductions here.
