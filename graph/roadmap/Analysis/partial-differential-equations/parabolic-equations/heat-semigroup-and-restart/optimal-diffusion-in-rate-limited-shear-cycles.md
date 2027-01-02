# Optimal diffusion in rate-limited shear cycles

On $(\mathbb R/2\pi\mathbb Z)_x\times\mathbb R_y$, consider $u_t+F'(t)y u_x=\kappa\Delta u$, with $\kappa>0$. Fix a period $T>0$, rate bound $S>0$ and excursion cap $R\ge0$. A closed shear cycle is a Lipschitz strain $F:[0,T]\to\mathbb R$ with $F(0)=F(T)=0$, $|F'|\le S$ almost everywhere and $\max F-\min F\le R$. Its time occupation measure $\mu(E)=|\{t:F(t)\in E\}|$ has total mass $T$, not one.

**All attainable measures.** Besides $T\delta_0$, the measures are exactly those supported on some $[a,b]$, $a\le0\le b$, $0<b-a\le R$, of total mass $T$ and satisfying

$$\mu\ \ge\ \frac{2}{S}\,\mathbf1_{[a,b]}(z)\,dz.$$

When $R>0$, the excess over this compulsory travel time can have atoms or a singular continuous part. The inequality forces $b-a\le ST/2$ and, in this nonconstant case, support equal to $[a,b]$.

**All period operators.** A solution on $[0,\tau]$ is a weak solution $u\in C([0,\tau];L^2)$, with $L^2$ taken for $dx\,dy$: $\int_0^\tau\iint u\,(\varphi_t+F'(t)y\varphi_x+\kappa\Delta\varphi)\,dx\,dy\,dt=0$ for every smooth compactly supported $\varphi$ on $(0,\tau)\times(\mathbb R/2\pi\mathbb Z)\times\mathbb R$. For every $L^2$ initial datum there is exactly one. The operator restarting after one cycle maps $u(0)$ to $u(T)$; repeating the cycle $N$ times means using the $T$-periodic extension of $F$ on $[0,NT]$, and the $N$-period operator maps $u(0)$ to $u(NT)$. Fourier coefficients are $\hat u(k,\eta)=\int_0^{2\pi}\!\int_{\mathbb R}e^{-ikx-i\eta y}u(x,y)\,dy\,dx$ (the $y$-integral in the $L^2$ sense), and an operator $P$ is multiplication by $q(k,\eta)$ when $\widehat{Pu}=q\,\hat u$. Write $m=T^{-1}\int z\,d\mu$ and $v=T^{-1}\int(z-m)^2\,d\mu$. In the circle Fourier mode $k\in\mathbb Z$ and transverse angular frequency $\eta\in\mathbb R$, the operator restarting after one cycle is multiplication by

$$\exp\{-\kappa T[(\eta-km)^2+k^2(1+v)]\}.$$

Thus taking $(m,v)$ from the preceding set of measures parametrizes the entire attainable family; two cycles give the same period operator exactly when both moments agree. Repeating a given cycle $N\ge1$ times raises the multiplier to its $N$th power. On data with zero circle mean for almost every $y$, the smallest attainable $N$-period $L^2$ operator norm is

$$\exp\{-N\kappa T(1+v_*)\},\qquad v_*=\frac{r^2}{4}-\frac{r^3}{3ST},\qquad r=\min(R,ST/2).$$

For $r>0$ all optimal strains have excursion $r$. On the time circle they make one ascent at speed $S$ and one descent at speed $S$, and spend time $(T-2r/S)/2$ at **each** extreme. The vertical placement and time origin must respect $F(0)=0$; apart from that they are free. In particular if the excursion cap is inactive, the primitive is triangular, not sinusoidal. If $R=0$ the zero strain is the only possibility. These are minimizers over protocols; no nonzero $L^2$ input attains the worst-case norm for a fixed protocol.

## Depends on

- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)

## Expansion

A good expansion links:

- Necessity of the occupation-measure conditions: $\mu\ge\frac2S\mathbf1_{[a,b]}(z)\,dz$, $b-a\le ST/2$ and support equal to $[a,b]$ for a nonconstant cycle.
- Sufficiency: every such measure is the occupation measure of a closed shear cycle, built from a quantile function and a descent at speed $S$.
- Examples, for $R>0$, of attainable measures whose excess has an atom or a singular continuous part.
- Existence and uniqueness of weak solutions in $C([0,\tau];L^2)$, with the explicit Fourier evolution of each mode.
- The period multiplier $\exp\{-\kappa T[(\eta-km)^2+k^2(1+v)]\}$, and its $N$th power for $N$ repetitions.
- The $L^2$ norm $\exp\{-N\kappa T(1+v)\}$ of the $N$-period operator on data with zero circle mean, not attained by any nonzero input.
- The deficit identity bounding $v$ by $\frac{w^2}4-\frac{w^3}{3ST}$ for a measure on an interval of length $w$, with its equality case.
- The description of the optimal strains: one ascent and one descent at speed $S$, with equal dwell times at the two extremes.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for the setting: the complex Fourier series conventions on the circle.

The main result is derived here.
