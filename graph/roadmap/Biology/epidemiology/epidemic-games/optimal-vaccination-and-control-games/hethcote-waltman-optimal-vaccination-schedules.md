# Hethcote–Waltman optimal vaccination schedules in a deterministic epidemic

For a discrete-time SIR epidemic with per-dose vaccination cost and per-infection cost, an optimal vaccination schedule exists and is computed by backward dynamic programming, the value functions satisfying an explicit Bellman recursion on the susceptible–infective state.

Let a discrete-time SIR epidemic evolve over periods $k=0,1,\dots,K$ with susceptibles $s_k\ge 0$ and infectives $i_k\ge 0$. In period $k$ a number $w_k\in[0,\min(s_k,\bar w)]$ of susceptibles is vaccinated at cost $c_v>0$ each, with capacity $\bar w>0$; then new infections $\phi(s_k-w_k,i_k)=(s_k-w_k)(1-e^{-\beta i_k})$ occur, $\beta>0$, each costing $c_I>0$, and current infectives are removed, so $s_{k+1}=(s_k-w_k)e^{-\beta i_k}\ge 0$ and $i_{k+1}=\phi(s_k-w_k,i_k)\ge 0$. Let $V_k(s,i)$ be the minimal remaining cost from state $(s,i)$ at period $k$.

**Theorem (Hethcote and Waltman, 1973).** Under the hypotheses above, an optimal schedule exists, $V_{K+1}\equiv 0$, and for $k=K,\dots,0$

$$
V_k(s,i)=\min_{0\le w\le\min(s,\bar w)}\Bigl[c_vw+c_I\,\phi(s-w,i)+V_{k+1}\bigl((s-w)e^{-\beta i},\ \phi(s-w,i)\bigr)\Bigr],
$$

each $V_k$ is continuous, and any choice of minimizers $w_k^*(s,i)$ in the recursion, applied along the trajectory, gives an optimal schedule; the source computes such schedules and compares them with policies of constant vaccination effort.

## Depends on

None.

## Proof depends on

- [Bellman fixed point and the principle of optimality](../../../../Economics/macroeconomic-models/dynamic-and-stochastic-macroeconomics/recursive-dynamic-programming/bellman-fixed-point-and-principle-of-optimality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Discrete-time controlled SIR model with nonnegative chain-binomial-type incidence, costs and capacity.
2. Continuity of the value functions by backward induction and existence of minimizers on compact action sets.
3. Bellman recursion and construction of optimal schedules from minimizers.

## Sources

- [H. W. Hethcote and P. Waltman, *Optimal vaccination schedules in a deterministic epidemic model*, Mathematical Biosciences 18 (1973), 365-381](https://doi.org/10.1016/0025-5564(73)90011-4)
