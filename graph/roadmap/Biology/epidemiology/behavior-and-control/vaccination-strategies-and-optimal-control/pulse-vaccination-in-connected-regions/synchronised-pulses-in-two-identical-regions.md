# Synchronised pulses minimise the reproduction number of two identical regions

Let $b,\mu,m,\beta,\tau>0$, $\gamma\ge0$ and $0<\psi\le1$. Two identical regions have susceptibles

$$
\dot S_1=b-\mu S_1+m(S_2-S_1),\qquad\dot S_2=b-\mu S_2+m(S_1-S_2) .
$$

In both, a pulse vaccination removes the fraction $\psi$ of the susceptibles once in each period $\tau$, in the first region at the times $n\tau$ and in the second one at the times $n\tau+\varphi$, where $0\le\varphi\le\tau$. For $\varphi=0$ and $\varphi=\tau$ both regions have their pulses at the same times. Let $\overline S^\varphi$ be the [periodic solution](disease-free-periodic-solution-with-regional-pulses.md), and let $R_e(\varphi)$ be the larger one of

$$
R_i(\varphi)=\frac{\beta}{(\mu+\gamma)\tau}\int_0^\tau\overline S_i^\varphi(t)\,dt,\qquad i=1,2,
$$

which is the [reproduction number](reproduction-number-of-regions-that-do-not-exchange-infection.md) if the regions do not exchange infection. Put $\lambda=\mu+2m$, $K=2b/\mu$, $P=e^{-\mu\tau}$, $L=e^{-\lambda\tau}$ and

$$
A=2+\psi\Bigl(\frac P{1-P}+\frac L{1-L}\Bigr),\qquad g(t)=\frac{e^{-\mu t}}{1-P}-\frac{e^{-\lambda t}}{1-L},\qquad\Delta=A^2-\psi^2g(\varphi)g(\tau-\varphi)>0 .
$$

1. The values of $\overline S_1^\varphi$ and $\overline S_2^\varphi$ immediately before their own pulses are $x=K(A-\psi g(\tau-\varphi))/\Delta$ and $y=K(A-\psi g(\varphi))/\Delta$, and

    $$
    R_{1,2}(\varphi)=\frac\beta{(\mu+\gamma)\tau}\Bigl(\frac{b\tau}\mu-\frac{\psi(x+y)}{2\mu}\pm\frac{\psi(y-x)}{2\lambda}\Bigr),
    $$

    with the sign $+$ for $R_1$. Moreover $R_2(\varphi)=R_1(\tau-\varphi)$.
2. $R_e(\varphi)>R_e(0)=R_e(\tau)$ for $0<\varphi<\tau$: synchronised pulses give the strict global minimum.
3. $R_e=R_2$ on $[0,\tau/2]$ and $R_e=R_1$ on $[\tau/2,\tau]$. The function $R_e$ is smooth on each of these intervals, but it has a corner at $\varphi=\tau/2$, with one-sided derivatives $-\kappa$ and $\kappa$ for some $\kappa>0$. So it has a strict local minimum there.
4. With $\widehat R_0=\beta b/(\mu(\mu+\gamma))$, the reproduction number without pulses, the mean value $\tfrac12(R_1+R_2)$ has the right derivative

    $$
    \widehat R_0\,\frac{m\,\psi^2(e^{\mu\tau}-1)^2}{2\mu\tau\,(e^{\mu\tau}-1+\psi)^2}
    $$

    at $\varphi=0$, and $R_e'(0^+)$ is larger than this number.

## Depends on

- [The disease-free periodic solution with regional pulse vaccination](disease-free-periodic-solution-with-regional-pulses.md)
- [Reproduction number of regions that do not exchange infection](reproduction-number-of-regions-that-do-not-exchange-infection.md)

## Proof depends on

- [The disease-free periodic solution with regional pulse vaccination](disease-free-periodic-solution-with-regional-pulses.md), for the uniqueness of the periodic solution

## Expansion

Compare the statement with Theorem 5 of the cited article: the slopes at $\varphi=0$, and the behaviour at $\varphi=\tau/2$.

## Sources

- Cameron Browne, Robert Smith?, Lydia Bourouiba, "From regional pulse vaccination to global disease eradication: insights from a mathematical model of Poliomyelitis", Journal of Mathematical Biology 71(1) (2015), 215–253, <https://doi.org/10.1007/s00285-014-0810-y>; arXiv version (2013), <https://doi.org/10.48550/arXiv.1309.0265>, to which the locators refer: Section 6, Theorem 5, for the synchronisation of the pulses.

The statement in this form, with the closed formulas, and its proof are derived here.
