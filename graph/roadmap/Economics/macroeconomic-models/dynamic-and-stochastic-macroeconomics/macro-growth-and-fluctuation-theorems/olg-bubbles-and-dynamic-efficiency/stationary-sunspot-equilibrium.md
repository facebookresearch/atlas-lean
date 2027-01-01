# Stationary sunspot equilibrium

A stationary sunspot equilibrium is a rational-expectations equilibrium in which prices or allocations are a time-invariant, nonconstant function of an extrinsic Markov state that affects no preferences, endowments or technologies.

**Setting.** Fundamentals are nonrandom. An extrinsic state $s_t$ follows a Markov chain on $S=\{1,\dots,k\}$, $k\ge2$, with transition matrix $\Pi=(\pi_{ij})$, $\pi_{ij}\ge0$, $\sum_j\pi_{ij}=1$. The leading example is the monetary overlapping-generations economy: a constant population of two-period-lived consumers with endowment $(e_1,e_2)$, $e_1>0$, $e_2\ge0$, utility $u(c_1)+v(c_2)$ with $u,v$ strictly increasing, strictly concave and $C^1$, and a constant money stock $M>0$ held by the old.

**Definition (Stationary sunspot equilibrium).** A stationary sunspot equilibrium is a map $\phi:S\to\mathbb{R}$ giving the endogenous variable as $\phi(s_t)$, such that agents optimize given expectations computed with $\Pi$, markets clear in every state, and $\phi(i)\ne\phi(j)$ for some $i,j\in S$. In the monetary example, with real balances $m(i)=M/p(i)\in(0,e_1)$, the conditions are

$$
u'\big(e_1-m(i)\big)\,m(i)=\sum_{j=1}^{k}\pi_{ij}\,v'\big(e_2+m(j)\big)\,m(j),\qquad i\in S .
$$

A constant solution is a deterministic monetary steady state, not a sunspot equilibrium.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Azariadis (1981), Self-fulfilling prophecies, Journal of Economic Theory 25(3), 380-396](https://doi.org/10.1016/0022-0531(81)90038-7)
- [Balasko and Shell (1980), The overlapping-generations model, I: The case of pure exchange without money, Journal of Economic Theory 23(3), 281-306](https://doi.org/10.1016/0022-0531(80)90013-7)
