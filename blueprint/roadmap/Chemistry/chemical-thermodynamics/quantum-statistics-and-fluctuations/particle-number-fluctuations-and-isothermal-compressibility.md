# Particle-number fluctuations and isothermal compressibility

In the grand canonical ensemble the variance of the particle number equals $\langle N\rangle\,nkT\kappa_T$, where $n$ is the mean density and $\kappa_T$ the isothermal compressibility. Large compressibility near a critical point means large density fluctuations, the source of critical opalescence.

Let $V>0$, $T>0$, $\beta=1/(kT)$ with $k>0$. Let $Q_0=1$ and $Q_N\ge0$ for $N=1,2,\dots$ (canonical partition functions at fixed $V,T$), with $Q_N>0$ for at least one $N\ge1$, and let $I\subseteq\mathbb R$ be a nonempty open interval on which

$$\Xi(\mu)=\sum_{N\ge0}e^{\beta\mu N}Q_N<\infty .$$

For $\mu\in I$ let $P_\mu(N)=e^{\beta\mu N}Q_N/\Xi(\mu)$, write $\langle\cdot\rangle$ for its mean, and define the grand-canonical pressure and density

$$p(\mu)=\frac{kT}{V}\ln\Xi(\mu),\qquad n(\mu)=\frac{\langle N\rangle}{V}.$$

The sources state items 1–3 for $N$ particles in a volume $V$ (Kardar, (V.52)–(V.54); Tong, §5.1.3); for arbitrary coefficients as above, the smoothness of $\Xi$ and the strict inequalities are derived (see the Expansion). Then $\Xi$ is smooth on $I$, $n(\mu)>0$, and

1. $\langle N\rangle=V\,dp/d\mu$, so $dp/d\mu=n$;
2. $\operatorname{Var}N=\langle N^2\rangle-\langle N\rangle^2=kT\,d\langle N\rangle/d\mu>0$;
3. with the isothermal compressibility of this equation of state, $\kappa_T=\dfrac1n\,\dfrac{dn/d\mu}{dp/d\mu}=\dfrac1{n^2}\dfrac{dn}{d\mu}$,

$$\operatorname{Var}N=\langle N\rangle\,n\,kT\,\kappa_T,\qquad\text{equivalently}\qquad \frac{\operatorname{Var}N}{\langle N\rangle^2}=\frac{kT\kappa_T}{V}.$$

In particular $\kappa_T>0$. For the classical ideal gas, $Q_N=q_1^N/N!$ with a one-particle partition function $q_1>0$ gives a Poisson law, $\operatorname{Var}N=\langle N\rangle$ and $\kappa_T=1/(nkT)$, as item 3 requires.

Near a fluid critical point the compressibility becomes large, increasing $\operatorname{Var}(N)/\langle N\rangle$ at fixed $n$ and $T$. Enhanced density fluctuations scatter light strongly (critical opalescence). The number variance alone does not determine the scattered intensity at a fixed nonzero angle. Einstein's 1910 theory of the effect, as Sen (§3.11) describes it, assumes that fluctuations in neighbouring volume elements are uncorrelated.

## Depends on

None.

## Proof depends on

None.

## Expansion

**Derived (not in the cited sources).** $\Xi$ is a power series in $e^{\beta\mu}$ with nonnegative coefficients, finite on $I$, hence smooth there with termwise derivatives. Then $\partial_\mu\ln\Xi=\beta\langle N\rangle$ gives item 1, and $\partial_\mu^2\ln\Xi=\beta^2\operatorname{Var}N$ gives item 2. The variance is positive because both $N=0$ and some $N\ge1$ have positive probability, which also gives $n>0$. Item 3 is algebra: $kT\,d\langle N\rangle/d\mu=kTV\,dn/d\mu=kTV n^2\kappa_T=\langle N\rangle nkT\kappa_T$. Here $\kappa_T$ is $-(1/v)(\partial v/\partial p)_T$ for the specific volume $v=1/n$, written along the curve $\mu\mapsto(p(\mu),n(\mu))$ at fixed $T$ and $V$.

## Sources

- A. Einstein, Theorie der Opaleszenz von homogenen Flüssigkeiten und Flüssigkeitsgemischen in der Nähe des kritischen Zustandes, *Annalen der Physik* 338 (1910) 1275–1298, [doi:10.1002/andp.19103381612](https://doi.org/10.1002/andp.19103381612), as cited by Sen, §3.11 (historical attribution; not read here).
- M. Kardar, *Statistical Mechanics I: Statistical Mechanics of Particles*, MIT OpenCourseWare 8.333 (Fall 2013), [Lecture 17](https://ocw.mit.edu/courses/8-333-statistical-mechanics-i-statistical-mechanics-of-particles-fall-2013/resources/lecture-17/), Section V.D, eqs. (V.52)–(V.54), p. 108: the grand-canonical identity $\langle N^2\rangle_c/\langle N\rangle=nk_BT\kappa_T$.
- D. Tong, *Statistical Physics*, University of Cambridge lecture notes, [online](https://www.damtp.cam.ac.uk/user/tong/statphys.html), Section 5.1.3, "Fluctuations": the same identity, and large density fluctuations where the compressibility diverges at the critical point.
- P. N. Sen, *Fluctuations Near Equilibrium*, LibreTexts, [§3.11](https://phys.libretexts.org/Bookshelves/Thermodynamics_and_Statistical_Mechanics/Fluctuations_Near_Equilibrium/03%3A_Critical_Opalescence-_From_Einsteins_Theory_to_Correlation_Functions/3.11%3A_Beyond_Einstein-_The_Ornstein-Zernike_Correction), with the [chapter introduction](https://phys.libretexts.org/Bookshelves/Thermodynamics_and_Statistical_Mechanics/Fluctuations_Near_Equilibrium/03%3A_Critical_Opalescence-_From_Einsteins_Theory_to_Correlation_Functions): critical opalescence from the density fluctuations, Einstein's assumption of uncorrelated volume elements, and the Ornstein–Zernike correction.
