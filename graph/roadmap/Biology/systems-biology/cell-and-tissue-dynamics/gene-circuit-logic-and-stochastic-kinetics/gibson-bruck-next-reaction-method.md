# Gibson-Bruck theorem: the next reaction method samples exact trajectories of the chemical master equation while reusing random numbers

The next reaction method samples exact trajectories of a stochastic reaction network while reusing exponential random numbers, by rescaling stored putative firing times when propensities change and storing residuals for reactions that become impossible.

Let a stochastic reaction network have reactions $R_1,\dots,R_M$ with propensities $a_j(x)\ge0$ and state-change vectors $\nu_j$, defining a continuous-time Markov chain. The method keeps for each reaction a putative absolute firing time $\tau_j\in(t,\infty]$ and, when $a_j=0$, a stored residual $r_j>0$. Initially, draw independent standard exponentials $E_j$ and set $\tau_j=t_0+E_j/a_j(x_0)$ if $a_j(x_0)>0$, and $\tau_j=\infty$ with $r_j=E_j$ otherwise. If all propensities vanish the chain is absorbed and the method stops. Otherwise fire the reaction $\mu$ with smallest $\tau_\mu$, set $t=\tau_\mu$ and $x\leftarrow x+\nu_\mu$, draw a fresh exponential $E$ and set $\tau_\mu=t+E/a_\mu(x)$ if $a_\mu(x)>0$, and $\tau_\mu=\infty$ with $r_\mu=E$ otherwise. For every other reaction $j$, update with $a_j^{\mathrm{old}}$ and $a_j^{\mathrm{new}}$ the propensities before and after the firing, by the rule displayed below.

**Theorem (Gibson and Bruck, 2000).** Under the hypotheses above, the sequence of states and jump times produced has exactly the law of the continuous-time Markov chain defined by the propensities, the same law as Gillespie's direct method:

$$
\tau_j\leftarrow\begin{cases}t+\dfrac{a_j^{\mathrm{old}}}{a_j^{\mathrm{new}}}(\tau_j-t), & a_j^{\mathrm{old}}>0,\ a_j^{\mathrm{new}}>0,\\ \infty,\ \ \text{storing}\ r_j=a_j^{\mathrm{old}}(\tau_j-t), & a_j^{\mathrm{old}}>0,\ a_j^{\mathrm{new}}=0,\\ t+r_j/a_j^{\mathrm{new}}, & a_j^{\mathrm{old}}=0,\ a_j^{\mathrm{new}}>0,\\ \infty, & a_j^{\mathrm{old}}=a_j^{\mathrm{new}}=0 .\end{cases}
$$

The rescaling preserves the remaining internal time $a_j(\tau_j-t)$, which by memorylessness is a standard exponential independent of the past. With a dependency graph and an indexed priority queue, each updated reaction costs $O(\log M)$, so a firing costs $O((d+1)\log M)$, where $d$ is the number of reactions whose propensities depend on species changed by the fired reaction.

## Depends on

- [Gillespie direct method (stochastic simulation algorithm)](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/gillespie-direct-method.md)

## Proof depends on

- [Gillespie direct method (stochastic simulation algorithm)](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/gillespie-direct-method.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. First-reaction method and memorylessness of exponential clocks.
2. Internal-time invariance: rescaling and residual storage preserve independent standard exponential residual clocks.
3. Proof that the method generates the correct joint law of reaction times and types, equivalent to the direct method.
4. Complexity via dependency graph and indexed priority queue.

## Sources

- [M. A. Gibson and J. Bruck, *Efficient exact stochastic simulation of chemical systems with many species and many channels*, Journal of Physical Chemistry A 104(9) (2000), 1876-1889.](https://doi.org/10.1021/jp993732q)
