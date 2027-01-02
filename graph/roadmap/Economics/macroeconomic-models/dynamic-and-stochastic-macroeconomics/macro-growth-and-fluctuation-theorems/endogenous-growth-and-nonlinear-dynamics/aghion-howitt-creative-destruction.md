# Aghion-Howitt stationary research equilibrium

In the Schumpeterian growth model, research arbitrage between manufacturing and research labor pins down a unique stationary amount of research; average growth is the arrival rate of innovations times the log quality step, and it can exceed or fall short of the optimum.

**Setting.** Consider a single-line quality-ladder economy with labor $L>0$ split into manufacturing $x$ and research $n$, $x+n=L$. Final output is $y_t=A_tx^{\alpha}$ with $0<\alpha<1$; the intermediate is produced one-for-one from labor by the current monopolist. Innovations arrive at Poisson rate $\lambda n$, $\lambda>0$, and multiply $A_t$ by $\gamma>1$. Consumers are risk neutral with discount rate $r>0$. Let $\omega$ be the productivity-adjusted wage.

**Theorem (Aghion and Howitt 1992).** If $\lambda\gamma(1-\alpha)L>\alpha r$, there is a unique stationary research equilibrium with positive research, in which $\hat n\in(0,L)$ is the unique solution of

$$
1=\frac{\lambda\gamma\frac{1-\alpha}{\alpha}(L-\hat n)}{r+\lambda\hat n},
$$

namely $\hat n=\dfrac{\gamma\frac{1-\alpha}{\alpha}L-\frac{r}{\lambda}}{1+\gamma\frac{1-\alpha}{\alpha}}$; otherwise the unique stationary equilibrium has $\hat n=0$. Log output follows a compound Poisson process with drift, and the average growth rate is

$$
\lim_{t\to\infty}\frac{\ln y_t}{t}=\lambda\hat n\ln\gamma\quad\text{almost surely}.
$$

When the planner's welfare is finite, for which $r>\lambda(\gamma-1)L$ suffices, the equilibrium research level may be above or below the planner's level: the intertemporal spillover and the appropriability effect push it below, while business stealing pushes it above, and each case occurs for some parameters.

## Depends on

- [Quality-ladder creative-destruction economy](quality-ladder-economy.md)

## Proof depends on

None.

## Expansion

- The monopolist facing inverse demand $\alpha A x^{\alpha-1}$ and wage $\omega A$ chooses $x=\tilde x(\omega)$ with profit $\tilde\pi(\omega)A=\frac{1-\alpha}{\alpha}\omega\tilde x(\omega)A$.
- The value of the next innovation is $\gamma\tilde\pi A/(r+\lambda n)$, and research arbitrage $\omega=\lambda\gamma\tilde\pi/(r+\lambda n)$ with $x=L-n$ yields the displayed equation; its right side is strictly decreasing in $n$, giving uniqueness.
- The strong law of large numbers for the Poisson count gives the growth rate; comparing with the planner's arbitrage equation identifies the three effects.

## Sources

- [Aghion and Howitt, A model of growth through creative destruction, Econometrica 60 (1992)](https://doi.org/10.2307/2951599)
