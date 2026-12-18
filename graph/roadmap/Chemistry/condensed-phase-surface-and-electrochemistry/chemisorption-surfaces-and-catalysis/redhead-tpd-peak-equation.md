# Redhead Peak Equation for Temperature-Programmed Desorption

Under linear heating, first-order Polanyi–Wigner desorption has a unique rate peak at the $T_p$ solving $E/(RT_p^2)=(\nu_1/\beta)e^{-E/RT_p}$, independent of initial coverage; for second order the peak condition involves the coverage and $T_p$ falls with initial coverage.

Let the coverage $\theta(t)>0$ obey $-d\theta/dt=\nu_n\theta^n\exp(-E/RT)$ with order $n\in\{1,2\}$, constant activation energy $E>0$ and prefactor $\nu_n>0$, under linear heating $T=T_0+\beta t$ with $\beta>0$, $T_0>0$ and $\theta(T_0)=\theta_0>0$. Write $r(T)=-d\theta/dt$ for the desorption rate as a function of $T$.

**(i) First order.** Let $T_p$ be the unique positive solution of

$$
\frac{E}{RT_p^2}=\frac{\nu_1}{\beta}\exp\Big(-\frac{E}{RT_p}\Big).
$$

If $T_p>T_0$, then $r$ is strictly increasing on $[T_0,T_p]$ and strictly decreasing on $[T_p,\infty)$, so $T_p$ is the unique peak, and it does not depend on $\theta_0$. Equivalently $E/RT_p+\ln(E/RT_p)=\ln(\nu_1T_p/\beta)$; replacing $\ln(E/RT_p)$ by $3.64$, its value at $E/RT_p\approx38$, gives Redhead's approximation $E\approx RT_p\big[\ln(\nu_1T_p/\beta)-3.64\big]$.

**(ii) Second order.** At any interior critical point $T_p$ of $r$,

$$
\frac{E}{RT_p^2}=\frac{2\nu_2\theta(T_p)}{\beta}\exp\Big(-\frac{E}{RT_p}\Big).
$$

If moreover the temperature integral is replaced by its standard asymptotic form $\int_{T_0}^{T}e^{-E/RT'}dT'\approx(RT^2/E)e^{-E/RT}$, then $\theta(T_p)=\theta_0/2$, the condition becomes $E/(RT_p^2)=(\nu_2\theta_0/\beta)e^{-E/RT_p}$, and its solution $T_p$ is strictly decreasing in $\theta_0$.

## Context

Temperature-programmed desorption is a standard way to measure adsorption energies and desorption kinetics, and the Redhead equation is its basic analysis tool. The coverage independence of the first-order peak and the downward shift of the second-order peak with coverage distinguish molecular from recombinative desorption.

## Depends on

None.

## Proof depends on

None.

## Expansion

Along the heating ramp $d\theta/dT=-(\nu_n/\beta)\theta^ne^{-E/RT}$, so $\frac{d}{dT}\ln r=\frac{E}{RT^2}+n\frac{d\ln\theta}{dT}=\frac{E}{RT^2}-\frac{n\nu_n}{\beta}\theta^{n-1}e^{-E/RT}$. For $n=1$ this vanishes iff $T^2e^{-E/RT}=\beta E/(R\nu_1)$, and the left side is strictly increasing from $0$ to $\infty$, giving a unique root with $d\ln r/dT$ positive before and negative after it. For $n=2$ the critical-point condition is immediate; integrating gives $1/\theta(T)-1/\theta_0=(\nu_2/\beta)\int_{T_0}^Te^{-E/RT'}dT'$, and inserting the asymptotic integral into the peak condition yields $1/\theta(T_p)-1/\theta_0=1/(2\theta(T_p))$, i.e. $\theta(T_p)=\theta_0/2$, after which monotonicity in $\theta_0$ follows as in the first-order case. The prerequisites are separable ODEs, monotonicity of $T^2e^{-E/RT}$, and the asymptotic expansion of the exponential temperature integral.

## Sources

- [P. A. Redhead, Thermal desorption of gases, Vacuum 12 (1962) 203–211](https://doi.org/10.1016/0042-207X%2862%2990978-8)
