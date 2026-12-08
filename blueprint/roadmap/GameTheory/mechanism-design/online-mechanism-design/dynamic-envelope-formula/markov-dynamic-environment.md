# Markov dynamic environment

A [regular dynamic environment](regular-dynamic-environment.md) is *Markov* if for every agent $i$: (i) $U_i(\theta, x) = \sum_{t \ge 0} \delta^t u_{it}(\theta_t, x^t)$, where $\theta_t = (\theta_{1t}, \dots, \theta_{nt})$ is the period-$t$ type profile; (ii) for all $t \ge 1$ and $x^{t-1}_i$, the kernel $F_{it}(\theta^{t-1}_i, x^{t-1}_i)$ depends on $\theta^{t-1}_i$ only through $\theta_{i,t-1}$, and there are constants $\phi_i$ and $(E_{it})_t$ with $\delta\phi_i < 1$ and $\|E_i\| < \infty$ such that $\mathbb{E}_{F_{i,t+1}(\theta_{it}, x^t_i)}[|\tilde\theta_{i,t+1}|]$ $\le \phi_i |\theta_{it}| + E_{i,t+1}$ for all $(\theta_{it}, x^t_i)$. Each agent's type process is then a Markov decision process, and his preferences over future lotteries depend on his type history only through his current type, though they may depend on past allocations. Every Markov process satisfies the bound in (ii) when the type sets $\Theta_{it}$ are bounded.

## Depends on

- [Regular dynamic environment](regular-dynamic-environment.md)

## Proof depends on

None.

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 3.3, Definition 5 and the discussion after it (p. 620).
