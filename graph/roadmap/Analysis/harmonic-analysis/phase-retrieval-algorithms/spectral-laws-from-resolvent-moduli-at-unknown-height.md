# Spectral laws from resolvent moduli at unknown height

Let $\mu$ be an arbitrary Borel probability on the real line, and $h>0$ a constant. At every labeled $x\in\mathbb R$ observe only

$$g(x)=|m_\mu(x+ih)|,\qquad m_\mu(z)=\int_{\mathbb R}\frac{d\mu(t)}{t-z}.$$

Neither the phase nor the height is measured. No density, support bound or moment assumption is made. The record determines the whole function $F(z)=m_\mu(z+ih)$ in the upper half-plane and a unique **broadened probability** $\nu$ there represented by $F=m_\nu$. It need not determine $\mu$. Instead, for admissible data the exact set of positive heights is $(0,H]$ for a finite endpoint $H>0$ determined by the countable positivity tests below. At each such height there is precisely one compatible law. The following tests also characterize admissibility.

**Recover the phase.** Require $g$ positive and continuous and $u=\log g$ to satisfy $|u(x)|\le C+2\log(1+|x|)$ for some finite $C$. For $\operatorname{Im}z>0$ form the regularized Schwarz integral

$$A(z)=\frac{1}{\pi i}\int_{\mathbb R}\left(\frac1{t-z}-\frac{t}{1+t^2}\right)u(t)\,dt,\qquad E(z)=e^{A(z)}.$$

Require $d=\lim_{y\to\infty}(-iy)E(iy)$ to exist with $|d|=1$. Set $F=E/d$. Require $\operatorname{Im}F>0$ in the upper half-plane and $|F(iy)|\le1/y$ for every $y>0$. Recover the representing probability $\nu$ by Stieltjes inversion. These tests alone recover a candidate broadened law. The following additional test decides whether it could have been observed at a strictly positive height.

**Remove the unknown broadening.** Compute the characteristic function $\phi$ of $\nu$. Let $H$ be the supremum of $a\ge0$ passing all the tests

$$\left[e^{a|t_j-t_k|}\phi(t_j-t_k)\right]_{j,k=1}^m\succeq0\qquad(m\ge1,\ t_1,\ldots,t_m\in\mathbb Q).$$

Reject if $H=0$. Otherwise each $0<h\le H$ is feasible and its law has characteristic function $e^{h|t|}\phi(t)$. In particular knowing the physical law has a nonzero singular component forces $h=H$, provided that extra hypothesis is consistent. If a finite first absolute moment is known instead, then necessarily

$$h=H=\lim_{t\downarrow0}\frac{1-|\phi(t)|}{t}.$$

Check the extra hypothesis on the recovered law before asserting existence in that subclass. Testing only the two-by-two matrices amounts to imposing $e^{a|t|}|\phi(t)|\le1$ for all $t$; the largest height passing this magnitude bound can strictly exceed $H$ even for admissible data.

## Depends on

- [Stieltjes transform of a probability measure](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): the sign convention is $m_\mu(z)=\int(t-z)^{-1}d\mu(t)$, with strictly positive imaginary part above the real axis. Write $C_a$ for the centered Cauchy probability of scale $a$, with density $a/[\pi(a^2+x^2)]$ if $a>0$, and $C_0=\delta_0$. Broadened law means the convolution $\nu=\mu*C_h$, not the law before observing at height $h$.
- [Characteristic function of a measure](../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md): use $\phi_\eta(t)=\int e^{itx}\,d\eta(x)$. Direct integration gives $\phi_{C_a}(t)=e^{-a|t|}$: at $t>0$ close the contour for the rational density times $e^{itz}$ in the upper half-plane and take the residue at $ia$ (the integral over the semicircle vanishes by quadratic decay); use conjugation at $t<0$ and normalization at zero. Convolution multiplies characteristic functions.

## Proof depends on

- [Stieltjes inversion formula](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md): we first show that the modulus uniquely reconstructs the complex transform, including its phase constant. For true data, $F_0(z)=m_\mu(z+ih)$ is analytic on a neighborhood of the closed upper half-plane and never vanishes there. The bound $|F_0|\le1/h$ is immediate. Choose $M$ with $p=\mu([-M,M])>0$. For $z=x+iy$, $y\ge0$,

$$|F_0(z)|\ge\operatorname{Im} F_0(z)\ge\frac{p(y+h)}{(M+|x|)^2+(y+h)^2}.$$

Thus $v(z)=\log|F_0(z)|$ is harmonic above the observation line, continuous up to it, and $|v(z)|\le C+2\log(1+|z|)$ there, after changing $C$. In particular the boundary growth test is necessary. The integral for $A$ converges absolutely, locally uniformly with its complex derivative, and its real part is the Poisson integral of $u$, namely its average at $x+yw$ under $C_1(dw)$. This extends continuously to the boundary with value $u(x)$: on a fixed neighborhood use continuity and concentration of the Poisson kernel, and outside that neighborhood its density is bounded by $O(y)/(x-t)^2$, integrable there against the logarithmic growth bound. Its absolute value in the whole half-plane is at most $C'+2\log(1+|x|+y)$ since $1+|x+yw|\le(1+|x|+y)(1+|w|)$ and $\log(1+|w|)$ is $C_1$-integrable.

Put $w=v-\operatorname{Re}A$. It vanishes continuously on the real axis, and $M_R=\sup_{|z|=R,\ \operatorname{Im}z\ge0}|w(z)|=O(\log(2+R))$. In the upper half-disc the barrier $b(z)=\operatorname{Re}\sqrt{-iz}$ (principal square root, continuous at zero) is harmonic and nonnegative, and on its semicircular arc $b(z)\ge\sqrt{R/2}$. On the diameter $w=0$. Applying the [Boundary maximum principle for subharmonic functions](../../potential-theory/subharmonic-functions/subharmonic-boundary-maximum-principle.md) to $\pm w-\sqrt{2/R}\,M_R b$ gives $|w(z)|\le\sqrt{2/R}\,M_R b(z)$ throughout. For each fixed $z$, the right side tends to zero; hence $v=\operatorname{Re}A$. Thus $F_0/E$ is holomorphic of constant modulus one and hence constant. By dominated convergence, $(-iy)F_0(iy)\to1$; indeed $|y/(t-i(y+h))|\le1$ and the pointwise normalized integrand tends to one. This determines $d$ and gives $F=F_0$. The positive imaginary part and the imaginary-axis bound follow from the integral.

Conversely the phase tests give a Herglotz function with the finite-measure bound on the imaginary axis. Teschl's representation gives a finite positive measure for it, with no additive constant; the normalization $(-iy)F(iy)\to1$ makes its mass one. The linked inversion formula recovers this probability uniquely (intervals with atom-free endpoints suffice). Also $|F(x+iy)|$ tends to $g(x)$ at every boundary point since $\operatorname{Re}A$ has the continuous boundary data just proved. This argument needs no assumed phase at a boundary point and no analytic continuation of a *proposed* boundary function.
- [Bochner's theorem](../../../Probability/characteristic-functions/bochner-s-theorem/bochner.md): for any probability $\eta$ and $\operatorname{Im}z>0$, integrate the decaying exponential in $t$ first to get

$$m_\eta(z)=i\int_0^\infty e^{itz}\phi_\eta(-t)\,dt.$$

Fubini applies by the exponential bound. Hence $m_{\mu*C_h}(z)=m_\mu(z+ih)$, including for laws with atoms. A candidate height $a$ is feasible as a convolution factor exactly when $e^{a|t|}\phi(t)$ is a characteristic function. This function is continuous with value one at zero. Bochner's theorem reduces the question to the displayed matrices; continuity extends the rational-point tests to all real tuples. Characteristic functions uniquely determine probabilities (equivalently their positive-time values here fix the Cauchy transform and its inversion). Thus each passing $a$ specifies one law. For a positive passing $a$, the equality of transforms inside the half-plane extends in modulus to the boundary because $m_\mu(x+ia)$ is continuous there, giving exactly $g$ rather than just almost-everywhere data.

Zero always passes. The passing set is closed by finite matrix positivity. It is an interval since a solution at $a$ gives the solution at each smaller $b$ by additionally convolving its law with $C_{a-b}$. It is bounded: choose a fixed $t>0$ close enough to zero that $|\phi(t)|>0$. Any passing $a$ has $e^{at}|\phi(t)|\le1$. This proves attainment, the stated admissibility test and the exact fiber. For $h<H$ the physical law is the top-height law convolved with $C_{H-h}$. It has an everywhere strictly positive continuous density, so cannot have a singular component. Nor can it have a finite first absolute moment: each translate of a nondegenerate Cauchy law has infinite first absolute moment, and Tonelli applies to the mixture. If the true $\mu$ has finite first absolute moment, dominated convergence gives $\phi_\mu(t)=1+it\int x\,d\mu(x)+o(t)$, hence $|\phi_\mu(t)|=1+o(t)$. Multiplication by the Cauchy factor yields the claimed cusp. The converse need not be assumed: the appropriate condition on $\mu$ can be checked after inversion.

**Why the Fourier envelope is insufficient.** The probability with density $q(x)=2x^2/[\pi(1+x^2)^2]$ has no positive Cauchy factor. Such a factor would give an everywhere positive continuous density, whereas $q$ is continuous and vanishes at zero. Its characteristic function is $(1-|t|)e^{-|t|}$, since $q$ is the scale-one Cauchy density plus its derivative in scale at one. Differentiate $e^{-a|t|}$ under the Fourier integral, justified by an integrable multiple of $(1+x^2)^{-1}$ for $a$ near one. This also checks normalization. Now broaden $q$ by any $C_b$, $b>0$, and take the modulus data at height $b$ of the law $q(x)dx$. The broadened law has $H=b$: a larger passing height would, by characteristic-function cancellation, give $q$ itself a positive Cauchy factor. Yet for $t\ge0$ one has $|1-t|\le e^{t/e}$ (for $t\le2$ the left side is at most one; for $t>2$ use $\log(t-1)\le\log t\le t/e$). Therefore $|\phi(t)|\le e^{-(b+1-1/e)|t|}$ on the full line. Every two-by-two test still passes at height $b+1-1/e>b$. Higher-order positivity, not just a high-frequency decay rate or a modulus bound, can be essential.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=135), AMS Graduate Studies in Mathematics 157 (2014), §3.4, (3.102) and Theorems 3.22–3.23, (3.103)–(3.104), printed p. 123, for recovery of the mass, finite-measure Borel representation and interval inversion. Verifying the forward bound (3.103) with the total measure as constant is posed as an exercise in Problem 3.22, printed p. 127. Phase recovery from the horizontal modulus, the broadened-law reconstruction, blind-height tests and counterexample are deductions here.
