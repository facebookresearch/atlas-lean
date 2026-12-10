# Well-posedness of the controlled HIV/PrEP SDE

This page concerns the controlled stochastic HIV model with pre-exposure prophylaxis (PrEP). It asks whether, for every adapted PrEP control with values in $[0,1]$, the system of stochastic differential equations has a unique global solution that stays positive, and how large the total population can grow.

**Setting.** On a filtered probability space carrying a Brownian motion $B$, susceptibles $S$, HIV-infected individuals without AIDS symptoms $I$, individuals in the chronic stage $C$, individuals with AIDS clinical symptoms $A$ and PrEP users $E$ evolve by

$$dS = \big[\Lambda - \beta\,\Phi\,S - (\mu + \psi + u)\,S + \theta E\big]dt - \sigma\,\Phi\,S\,dB, \qquad dI = \big[\beta\,\Phi\,S - \xi_3 I + \alpha A + \omega C\big]dt + \sigma\,\Phi\,S\,dB,$$

$$dC = [\phi I - \xi_2 C]\,dt, \qquad dA = [\rho I - \xi_1 A]\,dt, \qquad dE = [\psi S + u S - \xi_4 E]\,dt,$$

with force of infection $\Phi = I + \eta_C C + \eta_A A$, $\xi_1 = \alpha + \mu + d$, $\xi_2 = \omega + \mu$, $\xi_3 = \rho + \phi + \mu$, $\xi_4 = \mu + \theta$, and an adapted control $u(t) \in [0,1]$, the additional fraction of susceptibles put on PrEP. Here $\Lambda$ is the constant recruitment rate of susceptibles and $\mu$ the natural death rate. $\beta$ is the effective contact rate for HIV transmission, $\sigma$ the intensity of the noise in the force of infection, and $\eta_C$, $\eta_A$ the modification parameters for the infectiousness of classes $C$ and $A$. $\psi$ is the baseline rate at which susceptibles move to PrEP and $\theta$ the rate at which PrEP users stop PrEP. $\phi$ is the rate from $I$ to $C$ (infection under ART), $\rho$ the rate from $I$ to $A$, $\omega$ the rate from $C$ back to $I$ (absence of ART), $\alpha$ the rate from $A$ to $I$, and $d$ the AIDS-induced death rate; all are nonnegative constants. The total population is $N(t) = S(t) + I(t) + C(t) + A(t) + E(t)$, $\mathbb{R}^5_{+}$ is the set of vectors with five positive components, and a positive initial state is an initial value $(S(0), I(0), C(0), A(0), E(0)) \in \mathbb{R}^5_{+}$.

**Theorem.** Assume $\mu > 0$, and that $\sigma = 0$ or $\eta_C = \eta_A = 0$. For every positive initial state the controlled system has a unique global solution that stays in $\mathbb{R}^5_{+}$ almost surely, and the total population satisfies $\limsup_{t\to\infty} N(t) \le \Lambda/\mu$, with $N(t) \le \Lambda/\mu$ for all $t$ if $N(0) \le \Lambda/\mu$ (since $dN = (\Lambda - \mu N - dA)\,dt$, the limit need not be $\Lambda/\mu$ when $d > 0$).

## Expansion

Positivity and global existence follow from a Lyapunov argument on $\sum \log$ of the components, as for the uncontrolled stochastic HIV/PrEP model, because $u \in [0,1]$ enters only as a bounded extra removal rate from $S$ to $E$. The source states the theorem without the restriction on $\sigma$, $\eta_C$, $\eta_A$. Without it, the diffusion coefficient $\sigma(\eta_C C + \eta_A A)S$ of $I$ need not vanish at $I = 0$, and $I$ can then reach zero in finite time with positive probability. Under either restriction, each term of an equation that can be negative is proportional to that equation's own variable. The bound $dN \le (\Lambda - \mu N)\,dt$ also keeps every component bounded, and it requires $\mu > 0$.

## Sources

- Jasmina Ɖorđević, Kristina Rognlien Dahl, "Stochastic optimal control of pre-exposure prophylaxis for HIV infection for a jump model", Journal of Mathematical Biology 89 (2024), 55, <https://doi.org/10.1007/s00285-024-02151-3>. Published version of arXiv:2009.03594, cited next; locators there refer to the arXiv version.
- Kristina Rognlien Dahl, Jasmina Djordjević, "Stochastic optimal control of pre-exposure prophylaxis for HIV infection", arXiv:2009.03594 (2020), Theorem 2.1, <https://doi.org/10.48550/arXiv.2009.03594>.
