# Final-size relations under information-driven vaccination with distributed recovery

Consider the age-independent reduction of an immuno-epidemiological model in which recovery and death happen at distributed times after infection, and the vaccinated proportion $\rho(t)$ grows according to an information index $m(t)=m(I(t))$:

$$
\begin{aligned}
\dot S&=-\beta S(1-\rho)I\ \ (=:-J(t)),\\
\dot I&=J(t)-\int_0^t r(t-\zeta)J(\zeta)\,d\zeta-\int_0^t d(t-\zeta)J(\zeta)\,d\zeta,\\
\dot R&=\int_0^t r(t-\zeta)J(\zeta)\,d\zeta,\qquad \dot D=\int_0^t d(t-\zeta)J(\zeta)\,d\zeta,\\
\dot\rho&=\mathcal P(m(t))(1-\rho).
\end{aligned}
$$

Here $r,d\ge0$ are the recovery and death kernels, with $\int_\zeta^{t_0}(r+d)(\xi-\zeta)\,d\xi\le1$ for all $\zeta<t_0$: the fraction of a cohort that has recovered or died by any time is at most $1$. Then $1-\rho(t)=(1-\rho_0)\exp\{-\int_0^t\mathcal P(m(I(\zeta)))\,d\zeta\}$, and the limit $S_f=\lim_{t\to\infty}S(t)$ satisfies

$$
S_0-S_f=\int_0^\infty J,\qquad \ln\frac{S_0}{S_f}=\beta\int_0^\infty(1-\rho(t))I(t)\,dt .
$$

If the vaccination propensity is bounded below, $\mathcal P(m(I))\ge k>0$, then $1-\rho(t)\le(1-\rho_0)e^{-kt}$. Set $\Lambda=\beta(1-\rho_0)S_0/k$. The function $\mathcal G(x)=\ln x/(x-1)$ is strictly decreasing on $(0,1)$, with $\mathcal G(0^+)=+\infty$ and $\mathcal G(1^-)=1$. Suppose that $\Lambda>1$. Then there exists a unique $x^*\in(0,1)$ such that $\mathcal G(x^*)=\Lambda$.

## Remarks

The source writes $I(t)=\int_0^tJ-R(t)-D(t)$, bounds $\int_0^\infty(1-\rho)I$ by $\frac{1-\rho_0}{k}\int_0^\infty J$ (Section 3.2, the bound before (22)), and concludes $\frac{\ln(S_0/S_f)}{S_0-S_f}\le\frac{\beta(1-\rho_0)}{k}$ (22), which it writes, with $x=S_f/S_0$ and $\Lambda$, as $\ln x/(x-1)\le\Lambda$ (23), so that $x^*$ bounds the surviving fraction $x$ from below; this fails, see the Expansion. arXiv v1 prints this inequality as $\ln x/(x-1)\ge\Lambda$, its (4.13), a misprint; the refereed version prints $\le$.

The source states the threshold as "Suppose that $\Lambda > 1$. Then there exists a unique value $x^* \in (0, 1)$ such that" $\mathcal G(x^*)=\Lambda$ (Section 3.2, after (23)); its (22) divides by $S_0-S_f$, which presupposes $S_f<S_0$ and which it leaves implicit.

## Proof sketch

Integrating $\dot S=-J$ gives $S_0-S_f=\int_0^\infty J$, and integrating $\dot S/S=-\beta(1-\rho)I$ gives the logarithmic identity. Integrating the $\rho$ equation gives the formula for $1-\rho$, and $\mathcal P\ge k$ bounds its exponent by $-kt$. Since $\mathcal G$ is strictly decreasing on $(0,1)$ with the stated limits, it takes each value $\Lambda>1$ exactly once. The full age-distributed model is well posed: a Banach fixed-point argument applies when $\mathcal P$ is Lipschitz.

## Expansion

Derived here, not stated in the source: a final-size bound that keeps the initial infectives $I_0=I(0)>0$. In this reduced system they are never resolved, since the recovery and death terms act only on the cohorts $J$: integrating the $I$ equation gives $I(t)=I_0+\int_0^tJ(\xi)\big[1-\int_\xi^t(r+d)(s-\xi)\,ds\big]d\xi$, and the cohort condition puts the bracket in $[0,1]$. Multiplying by $1-\rho$ and exchanging the order of integration gives $\int_0^\infty(1-\rho)I\le I_0\int_0^\infty(1-\rho)+\int_0^\infty J(\xi)\int_\xi^\infty(1-\rho)\,d\xi$, and $1-\rho(t)\le(1-\rho_0)e^{-kt}$ bounds both inner integrals by $(1-\rho_0)/k$. Hence

$$
\ln\frac{S_0}{S_f}\le\frac{\beta(1-\rho_0)}{k}\big(I_0+S_0-S_f\big),
$$

which with $\iota=I_0/S_0$ reads $h(x)\le0$, where $h(x)=-\ln x-\Lambda(1+\iota-x)$. It needs only $\Lambda>0$, that is $\beta>0$ and $\rho_0<1$, not $\Lambda>1$: then $h$ is strictly convex on $(0,1]$ with $h(0^+)=+\infty$ and $h(1)=-\Lambda\iota<0$, so it has a unique zero $\hat x\in(0,1)$, and $h>0$ on $(0,\hat x)$, $h<0$ on $(\hat x,1]$. So the surviving susceptible fraction satisfies $x\ge\hat x$, and the attack ratio $1-S_f/S_0$ is at most $1-\hat x$. Since $1+\iota-x>0$, $h$ increases pointwise as $\Lambda$ decreases; a higher minimal vaccination propensity $k$ lowers $\Lambda$, which raises $\hat x$ and shrinks the bound on the epidemic. For $\Lambda>0$ the bound never forces $S_f=S_0$ when $I_0>0$: the initial infectives alone give $\ln(S_0/S_f)\ge\beta I_0\int_0^\infty(1-\rho)>0$. At $\beta=0$ or $\rho_0=1$, instead, $\Lambda=0$ and $h(x)=-\ln x$: $h(1)=0$, $h$ has no zero in $(0,1)$, $h(x)\le0$ forces $S_f=S_0$, and $\ln(S_0/S_f)$ and $\beta I_0\int_0^\infty(1-\rho)$ both vanish.

Derived here, not stated in the source: the bound without $I_0$ fails, for every $\Lambda>0$. Take $r=d=0$, $\mathcal P\equiv k$, $\beta>0$, $\rho_0<1$ and $I_0\ge S_0$. Then $I(t)=I_0+\int_0^tJ$ and $1-\rho(t)=(1-\rho_0)e^{-kt}$, so $\int_0^\infty(1-\rho)I=\frac{1-\rho_0}{k}\big(I_0+\int_0^\infty J(\xi)e^{-k\xi}\,d\xi\big)$, which exceeds $\frac{1-\rho_0}{k}\int_0^\infty J$ since $I_0\ge S_0>S_0-S_f=\int_0^\infty J$; so $\ln(S_0/S_f)>\frac{\beta(1-\rho_0)}{k}(S_0-S_f)$, against (22).

## Sources

- Samiran Ghosh, Malay Banerjee and Vitaly Volpert, "An Age-Distributed Immuno-Epidemiological Model with Information-Based Vaccination Decision", *Mathematics* 14 (2025), 162: Section 2.2 (condition (10)), Section 3 (the reduced model (11)–(15), whose case $\epsilon=1$, a fully effective vaccine, with $\beta=\hat\beta/N$, is the model here), Section 3.2 ((20)–(23)) and Appendix A (Theorem A2), <https://doi.org/10.3390/math14010162>.
- Preprint: Samiran Ghosh, Malay Banerjee and Vitaly Volpert, "An age-distributed immuno-epidemiological model with information-based vaccination decision", arXiv:2404.00365 (v1, 2024): Section 2 (condition (2.10)), Section 3 (Theorem 2) and Section 4 (the reduced system (4.1)–(4.5) and, in Section 4.1, the estimate (4.6)–(4.13)), <https://doi.org/10.48550/arXiv.2404.00365>.
