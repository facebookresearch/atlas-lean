# The critical contact process dies out

Fix an integer $d \ge 1$. The contact process on $\mathbb{Z}^d$ is the Markov process on configurations $\eta \in \{0, 1\}^{\mathbb{Z}^d}$ in which an infected site ($\eta(x) = 1$) recovers at rate $1$ and a healthy site becomes infected at rate $\lambda$ times the number of its infected nearest neighbours. Write $P^{\{0\}}_\lambda$ for the law started from a single infected site at the origin. The process dies out at $\lambda$ if $P^{\{0\}}_\lambda[\eta_t = \emptyset \text{ for some } t \ge 0] = 1$, and survives otherwise; by monotonicity in $\lambda$ the critical value is $\lambda_c = \inf\{\lambda : P^{\{0\}}_\lambda[\eta_t \ne \emptyset \text{ for all } t \ge 0] > 0\}$, and $0 < \lambda_c < \infty$. Self-duality gives $\lambda_c = \lambda_c'$, where $\lambda_c' = \inf\{\lambda : \bar\nu_\lambda \ne \delta_\emptyset\}$ is defined through the upper invariant measure $\bar\nu_\lambda$, the limiting law started from all sites infected.

The theorem of Bezuidenhout and Grimmett (1990), as stated by Steif and Warfheimer (2008, Theorem 1.1), is that the critical contact process dies out: at $\lambda = \lambda_c$ the process started from one infected site dies out almost surely, and hence $\bar\nu_{\lambda_c} = \delta_\emptyset$.

## Depends on

- [Upper invariant measure and nontrivial critical rate of the contact process](contact-process-upper-invariant-measure-and-critical-rate.md)

## Proof depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Self-duality of the contact process](contact-process-self-duality.md)

## Expansion

1. The model: the graphical construction of the contact process from Poisson processes, attractiveness, and monotonicity in $\lambda$.
2. Reuse the upper invariant measure identity: its one-site occupation probability is the probability of survival from a singleton. At criticality that probability vanishes. Translation invariance and countability of the lattice then make the upper invariant measure concentrate on the empty configuration.
3. The finite space–time block criterion of Bezuidenhout and Grimmett for the ordinary lattice process and its comparison with oriented percolation.
4. Infer extinction at $\lambda_c$ from the openness of the survival set and $0<\lambda_c<\infty$.

## Related statements

- [Critical extinction for the contact process in an evolving background](critical-extinction-in-an-evolving-background.md) concerns a different mathematical process and critical parameter $p_c$, rather than $\lambda_c$.

## Sources

- C. Bezuidenhout and G. Grimmett, [*The Critical Contact Process Dies Out*](https://doi.org/10.1214/aop/1176990627), *Annals of Probability* 18(4) (1990), 1462–1482 (original result and proof).
- J. E. Steif and M. Warfheimer, [*The critical contact process in a randomly evolving environment dies out*](https://alea.impa.br/articles/v4/04-16.pdf), *ALEA* 4 (2008), 337–357, §1, Theorem 1.1 (ordinary lattice conventions and restatement).
