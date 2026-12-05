# Periodic orbit of a periodically forced linear difference equation

Let $p \ge 1$ be an integer period, $\Upsilon(t)$ a nonnegative $\eta \times \eta$ matrix and $\Lambda(t) \in \mathbb R^\eta_{\ge 0}$ for $t \in \mathbb N$, both $p$-periodic: $\Upsilon(t+p) = \Upsilon(t)$, $\Lambda(t+p) = \Lambda(t)$. Consider

$$x(t+1) = \Upsilon(t)\, x(t) + \Lambda(t), \qquad x(0) = x_0 .$$

Define the transition products $\Phi(t,s) = \Upsilon(t-1)\Upsilon(t-2)\cdots\Upsilon(s)$ for $t > s$, $\Phi(s,s) = I$, and the monodromy matrix $\Phi = \Phi(p, 0)$.

**Theorem.** If every eigenvalue of $\Phi$ lies strictly inside the unit circle, i.e. $\rho(\Phi) < 1$, then the system has a unique $p$-periodic solution $x^*$, with initial value

$$x^*(0) = (I - \Phi)^{-1} \sum_{s=0}^{p-1} \Phi(p, s+1)\, \Lambda(s),$$

and every solution satisfies $x(t) - x^*(t) \to 0$ geometrically as $t \to \infty$. If $\Lambda \ge 0$ and $\Upsilon \ge 0$, then $x^* \ge 0$.

In the seasonal model of malaria in mosquitoes, $x(t)$ stacks the daily numbers of host-seeking mosquitoes, in total ($N_v$), infected ($O_v$) and infective ($S_v$), together with the cohorts still in their feeding cycle or in the parasite's development period. $\Lambda(t)$ is the seasonal emergence of new adults, and $\Upsilon(t)$ collects the daily probabilities of staying host-seeking, of feeding and surviving a feeding cycle, and of becoming infected. These depend periodically on host availability. Of the periodic field quantities, the delayed-oocyst and sporozoite proportions are ratios of components of $x^*$, namely $O^*_v/N^*_v$ and $S^*_v/N^*_v$. The parous proportion needs the separate parous model (9a)-(9b), whose periodic solution gives $M^* = F^*_v/N^*_v$ with $F_v$ the number of host-seeking parous mosquitoes, and the entomological inoculation rate of a host of type $i$ is $\Xi^*_i = (1/T)\, P_{A^i} P_{B_i} S^*_v / N_i$, where $T$ is the time step, $P_{A^i}(t)$ the probability that a mosquito finds a host of type $i$ on day $t$, $P_{B_i}(t)$ the probability that it then bites that host, and $N_i$ the number of hosts of type $i$.

## Expansion

Iterating the recursion over one period gives the affine map $x(t+p) = \Phi\, x(t) + \sum_{s=0}^{p-1} \Phi(p, s+1)\Lambda(s)$ at times $t \equiv 0 \pmod p$. A $p$-periodic solution is a fixed point of this map. When $\rho(\Phi) < 1$, $I - \Phi$ is invertible, so the fixed point exists and is unique, and the homogeneous equation has no nontrivial periodic solution. The difference $e(t) = x(t) - x^*(t)$ solves the homogeneous equation, so $e(kp) = \Phi^k e(0) \to 0$ geometrically. Nonnegativity follows from the Neumann series $(I - \Phi)^{-1} = \sum_{j \ge 0} \Phi^j$, whose terms are all nonnegative. In the malaria application the spectral-radius condition is not proved in general but is checked numerically for each parameter set. It expresses that, on average over a year, mosquitoes die faster than the feeding cycle returns them.

## Sources

- N. Chitnis, D. Hardy, T. Smith, "A periodically-forced mathematical model for the seasonal dynamics of malaria in mosquitoes", *Bulletin of Mathematical Biology* (2012), Section 2 (model (1a)–(1b) and (2a)–(2c), Eq. (5), Theorem 2.1 with proof via Cushing's theorem on periodic difference equations) and Section 2.4 (field-measurable quantities: parous model (9a)–(9b) and Eq. (10), delayed-oocyst and sporozoite proportions Eqs. (11)–(12), EIR Eq. (14)), <https://doi.org/10.1007/s11538-011-9710-0> (PMC3339865).
