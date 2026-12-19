# Minimax recovery of a bounded holomorphic value from noisy boundary data

Fix $z$ in the open unit disk $\mathbb D$, an arclength-measurable subset $E$ of its boundary $\mathbb T$, and $0<\varepsilon<1$. The unknown $f$ is holomorphic on $\mathbb D$ with $\sup_{\mathbb D}|f|\le1$. Its radial trace is $f^*$. The observation is any complex $g\in L^\infty(E)$ with $|g-f^*|\le\varepsilon$ almost everywhere on $E$; in particular $g$ need not be analytic data. Write $dm=d\theta/(2\pi)$, $P_z(\zeta)=(1-|z|^2)/|\zeta-z|^2$ and $d\omega_z=P_z\,dm$. Then the smallest possible worst-case absolute error is

$$
 \inf_{A:L^\infty(E)\to\mathbb C}\ \sup_{(f,g)\ \mathrm{admissible}} |A(g)-f(z)|=\varepsilon^{\omega_z(E)}.
$$

There is no restriction on the estimator in the infimum. A bounded complex-linear estimator attains it. Put

$$
 H(w)=\exp\!\left(\log(1/\varepsilon)\int_E\frac{\zeta+w}{\zeta-w}\,dm(\zeta)\right),\qquad
 A_z(g)=\frac{1}{H(z)}\int_E H^*(\zeta)g(\zeta)\,d\omega_z(\zeta).
$$

Thus boundary sets of equal harmonic measure at the target have the same optimal error, whether or not they are arcs.

## Depends on

- [Fatou's theorem on radial limits](../fatou-radial-limit.md): a bounded holomorphic function on the disk (an $H^\infty$ function) has a radial limit almost everywhere. The bound on its trace follows from the same bound in the disk.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): traces and observations are equivalence classes modulo arclength-null sets. For each fixed interior $z$, $P_z$ is strictly positive and bounded on the circle, so the class of null sets for $\omega_z$ is the same.
- [Harmonic measure](../../../potential-theory/perron-method-and-harmonic-measure/is-harmonic-measure.md): on the unit disk, the Poisson formula represents continuous boundary data by integration against $\omega_z$. Its mass is one, and $\omega_z(E)$ is the harmonic measure of the observed set.

## Proof depends on

- [Analytic On Nhd herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/analytic-on-nhd-herglotz-integral.md): the integral in the exponential defining $H$ is holomorphic: on each compact subdisk the integrand and its derivative in $w$ are uniformly bounded, and $\mathbf1_E$ is integrable. The exponential is nowhere zero.
- [Poisson Integral eq re herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/poisson-integral-eq-re-herglotz-integral.md): the real part of $(\zeta+w)/(\zeta-w)$ is $P_w(\zeta)$. Hence $|H(w)|=\varepsilon^{-\omega_w(E)}$, between $1$ and $1/\varepsilon$. Both $H$ and $1/H$ have bounded holomorphic traces; those traces are reciprocals since the product is one. It remains to identify their boundary moduli when $E$ is merely measurable.
- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): at almost every angle $\theta$, $b=\mathbf1_E(e^{i\theta})$ is the density of $E$. Put $B(s)=\int_{-s}^s|\mathbf1_E(e^{i(\theta+v)})-b|\,dv$; since $b$ is zero or one, differentiation gives $B(s)=o(s)$. The even angular kernel $p_r(s)=(1-r^2)/(1-2r\cos s+r^2)$ decreases on $[0,\pi]$. Given $\eta>0$, choose $\delta>0$ with $B(s)\le\eta s$ up to $\delta$. Integration by parts gives $\int_0^\delta p_r(s)dB(s)\le\eta[\delta p_r(\delta)+\int_0^\delta s(-p_r^\prime(s))ds]=\eta\int_0^\delta p_r(s)ds\le\pi\eta$ by the mass-one normalization. Outside that arc $p_r$ tends uniformly to zero as $r\uparrow1$. Thus $\omega_{re^{i\theta}}(E)\to b$. Taking radial limits where the traces exist gives $|H^*|=1/\varepsilon$ on $E$ and $|H^*|=1$ on its complement, almost everywhere.
- [Dirichlet problem on a disc](../../../potential-theory/poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): for any bounded holomorphic $h$ one has $h(z)=\int h^*\,d\omega_z$. Indeed for $|z|<r<1$ the Poisson formula for the continuous real and imaginary parts on the radius-$r$ disk gives $h(z)=\int_{\mathbb T}P_{z/r}(\zeta)h(r\zeta)\,dm(\zeta)$. The kernels converge uniformly to $P_z$ as $r\uparrow1$, and the uniformly bounded radial values converge almost everywhere, so dominated convergence proves the formula.
- [The Poisson kernel has average one](../../../potential-theory/poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md): apply reproduction to $h=Hf$. Its trace is $H^*f^*$ almost everywhere. Subtract the estimator integral: on $E$ the integrand in $H(z)(f(z)-A_z(g))$ has modulus $|H^*||f^*-g|\le1$, and off $E$ it has modulus $|H^*f^*|\le1$. Integration over the whole probability measure bounds the error by $1/|H(z)|=\varepsilon^{\omega_z(E)}$. The estimator is linear and bounded on all of $L^\infty(E)$ since its integral weight is bounded.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the reproduction limit above needs only almost-everywhere convergence and a constant integrable bound once $r$ is close to one. For the opposite inequality, take $g=0$ and the two inputs $f_+=1/H$, $f_-=-1/H$. Both have disk norm at most one and trace modulus $\varepsilon$ on the observed set. Any estimator returns the same number $a$ on both, so one of $|a-1/H(z)|,|a+1/H(z)|$ is at least $1/|H(z)|$ by the triangle inequality. This proves optimality even for nonlinear estimators, including when $E$ or its complement has measure zero.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the disk Poisson formula. The holomorphic multiplier for measurable observations, its almost-everywhere boundary modulus, the attaining estimator and the matching lower bound are deductions here.
