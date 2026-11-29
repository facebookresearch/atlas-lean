# Particle-number fluctuations and isothermal compressibility

In the grand canonical ensemble the variance of the particle number equals $\langle N\rangle\,nkT\kappa_T$, where $n$ is the mean density and $\kappa_T$ the isothermal compressibility. Large compressibility near a critical point means large density fluctuations, the source of critical opalescence.

Let $V>0$, $T>0$, $\beta=1/(kT)$ with $k>0$. Let $Q_0=1$ and $Q_N\ge0$ for $N=1,2,\dots$ (canonical partition functions at fixed $V,T$), with $Q_N>0$ for at least one $N\ge1$, and let $I\subseteq\mathbb R$ be a nonempty open interval on which

$$\Xi(\mu)=\sum_{N\ge0}e^{\beta\mu N}Q_N<\infty .$$

For $\mu\in I$ let $P_\mu(N)=e^{\beta\mu N}Q_N/\Xi(\mu)$, write $\langle\cdot\rangle$ for its mean, and define the grand-canonical pressure and density

$$p(\mu)=\frac{kT}{V}\ln\Xi(\mu),\qquad n(\mu)=\frac{\langle N\rangle}{V}.$$

Then $\Xi$ is smooth on $I$, $n(\mu)>0$, and

1. $\langle N\rangle=V\,dp/d\mu$, so $dp/d\mu=n$;
2. $\operatorname{Var}N=\langle N^2\rangle-\langle N\rangle^2=kT\,d\langle N\rangle/d\mu>0$;
3. with the isothermal compressibility of this equation of state, $\kappa_T=\dfrac1n\,\dfrac{dn/d\mu}{dp/d\mu}=\dfrac1{n^2}\dfrac{dn}{d\mu}$,

$$\operatorname{Var}N=\langle N\rangle\,n\,kT\,\kappa_T,\qquad\text{equivalently}\qquad \frac{\operatorname{Var}N}{\langle N\rangle^2}=\frac{kT\kappa_T}{V}.$$

In particular $\kappa_T>0$. For the classical ideal gas, $Q_N=q_1^N/N!$ with a one-particle partition function $q_1>0$ gives a Poisson law, $\operatorname{Var}N=\langle N\rangle$ and $\kappa_T=1/(nkT)$, as item 3 requires.

Einstein derived the relative-fluctuation form for a small volume element of a fluid from thermodynamic fluctuation theory, and combined it with the scattering of light by the resulting fluctuations of the dielectric constant: the scattered intensity grows with $kT\kappa_T$ and with the inverse fourth power of the wavelength, and diverges at the critical point, where $\kappa_T$ does.

## Depends on

None.

## Proof depends on

None.

## Expansion

$\Xi$ is a power series in $e^{\beta\mu}$ with nonnegative coefficients, finite on $I$, hence smooth there with termwise derivatives. Then $\partial_\mu\ln\Xi=\beta\langle N\rangle$ gives item 1, and $\partial_\mu^2\ln\Xi=\beta^2\operatorname{Var}N$ gives item 2. The variance is positive because both $N=0$ and some $N\ge1$ have positive probability, which also gives $n>0$. Item 3 is algebra: $kT\,d\langle N\rangle/d\mu=kTV\,dn/d\mu=kTV n^2\kappa_T=\langle N\rangle nkT\kappa_T$. Here $\kappa_T$ is $-(1/v)(\partial v/\partial p)_T$ for the specific volume $v=1/n$, written along the curve $\mu\mapsto(p(\mu),n(\mu))$ at fixed $T$ and $V$.

## Sources

- A. Einstein, Theorie der Opaleszenz von homogenen Flüssigkeiten und Flüssigkeitsgemischen in der Nähe des kritischen Zustandes, *Annalen der Physik* 338 (1910) 1275–1298, [doi:10.1002/andp.19103381612](https://doi.org/10.1002/andp.19103381612).
