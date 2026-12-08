# Stationary law of the pruned lookdown ancestral selection graph line count

Let $\sigma>0$, $\theta\ge0$ and $\nu_0+\nu_1=1$ with $\nu_0,\nu_1\ge0$, and let $Q$ be the rate matrix on $\mathbb N_0$ of the [pruned lookdown ancestral selection graph line count](pruned-lookdown-asg-line-counting-generator-froz.md): $q(0,1)=\sigma$ and, for $n\ge1$, $q(n,n+1)=(n+1)\sigma$, $q(n,n-1)=n(n+1)+n\theta\nu_1+\theta\nu_0$ and $q(n,n-\ell)=\theta\nu_0$ for $2\le\ell\le n$. Then:

1. the minimal chain of $Q$ is non-explosive from every state;
2. it is irreducible and positive recurrent on $\mathbb N_0$;
3. it has a unique stationary law $\rho=(\rho_n)_{n\ge0}$, characterized as the unique probability vector with $\rho Q=0$.

## Depends on

- [Generator of the pruned lookdown ancestral selection graph line count](pruned-lookdown-asg-line-counting-generator-froz.md)
- [Non-explosion criteria and Kolmogorov equations on a countable state space](non-explosion-criteria-and-kolmogorov-equations.md)

## Proof depends on

- [Invariant laws and positive recurrence for countable continuous-time chains](positive-recurrence-and-invariance-for-countable-ctmcs.md)
- [Normalized balance weights of a birth–death rate sequence](../../birth-death-processes/birth-death-balance-weights.md)

## Expansion

- **Non-explosion and irreducibility.** Take $V(n)=n+1$. The rate matrix has a finite row at each state, and only the jump up by one contributes positively to $QV$. Thus $QV(n)\le (n+1)\sigma=\sigma V(n)$, including at $n=0$. The finite-sublevel-set [non-explosion criterion](non-explosion-criteria-and-kolmogorov-equations.md) applies. When $\sigma>0$, each neighboring upward rate is positive and each downward rate $q(n,n-1)$ is at least $n(n+1)>0$ for $n\ge1$. Paths made of neighboring jumps give irreducibility.
- **Existence of an invariant law.** Use the time-stationary pruning construction between bottlenecks of the equilibrium unpruned chain in Remark 3 of the author manuscript. Its pruned count has a law invariant under time shifts. The domination bound in that remark is not by itself an argument for recurrence. The manuscript counts occupied levels starting at one. Subtract one from both states of its rate matrix in equation (9); a source state $k$ becomes $n=k-1$ on this page. The law in equation (10) gives $\rho_n=\mathbb P(L_0=n+1)$ in the manuscript's notation, and equation (11) is the balance equation under the same shift.
- **Balance and positive recurrence.** For a fixed destination $m$, every contribution from a state $j\ge m+2$ has rate $q(j,m)=\theta\nu_0$, so the incoming sum from those states is bounded by $\theta\nu_0$ for any probability vector. Only finitely many other terms remain. Apply the [countable-chain invariance and positive recurrence result](positive-recurrence-and-invariance-for-countable-ctmcs.md) to the irreducible, non-explosive minimal chain: its invariant probability gives positive recurrence, and it is the unique probability satisfying the coordinate balance equations.
- **Birth–death special case.** If $\theta\nu_0=0$, only neighboring jumps remain. For the [balance weights](../../birth-death-processes/birth-death-balance-weights.md), the ratio of successive weights is $\sigma/(n+2+\theta\nu_1)$ from state $n$ to $n+1$. The ratio tends to zero, giving a summable sequence. The normalized weights satisfy detailed balance, hence coordinate balance; the countable-chain result then identifies them with $\rho$.
- **Zero branching.** The case $\sigma=0$ lies outside the irreducible statement. State $0$ is absorbing, and a positive state jumps downward after a finite holding time. Starting at $n$, the chain therefore reaches $0$ after at most $n$ jumps almost surely. Its only invariant probability is $\delta_0$.

## Sources

- U. Lenz, S. Kluth, E. Baake and A. Wakolbinger, [*Looking down in the ancestral selection graph: a probabilistic approach to the common ancestor type distribution*](https://doi.org/10.1016/j.tpb.2015.01.005), *Theoretical Population Biology* 103 (2015), 27–37. [Author manuscript, arXiv:1409.0642v2](https://arxiv.org/abs/1409.0642v2), §5.2, equation (9) for the one-based rates, Remark 3 for the time-stationary pruning construction and domination bound, and equations (10)–(11) for the equilibrium law and balance.
