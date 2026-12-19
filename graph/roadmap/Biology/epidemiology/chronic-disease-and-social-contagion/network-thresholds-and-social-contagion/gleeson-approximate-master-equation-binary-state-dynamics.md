# Gleeson's approximate master equations for binary-state dynamics on networks

For binary-state dynamics on configuration-model networks, the approximate master equation (AME) tracks the fraction of degree-$k$ nodes in each state with $m$ active neighbours; it is a locally well-posed, mass-conserving system from which the pair approximation follows by a binomial closure.

Let $P(k)$ be a degree distribution on $\{1,\dots,k_{\max}\}$ and let a susceptible (infected) degree-$k$ node with $m$ infected neighbours switch state at rate $F_{k,m}\ge 0$ ($R_{k,m}\ge 0$). For fractions $s_{k,m},i_{k,m}\ge 0$ with $\sum_m(s_{k,m}+i_{k,m})=1$ define $\beta^s=\frac{\sum_kP(k)\sum_m(k-m)F_{k,m}s_{k,m}}{\sum_kP(k)\sum_m(k-m)s_{k,m}}$ and $\gamma^s=\frac{\sum_kP(k)\sum_m(k-m)R_{k,m}i_{k,m}}{\sum_kP(k)\sum_m(k-m)i_{k,m}}$, with $\beta^i,\gamma^i$ defined likewise using the weights $m$ in place of $k-m$, each set to $0$ when its denominator vanishes.

**Theorem (Gleeson, 2013).** Under the hypotheses above, with the convention $s_{k,-1}=s_{k,k+1}=i_{k,-1}=i_{k,k+1}=0$, on the open set where all four edge-class denominators are positive the AME system, consisting of the equation below together with the equation for $i_{k,m}$ obtained by replacing $-F_{k,m}s_{k,m}+R_{k,m}i_{k,m}$ with $F_{k,m}s_{k,m}-R_{k,m}i_{k,m}$ and $(\beta^s,\gamma^s,s)$ with $(\beta^i,\gamma^i,i)$ in the remaining terms, has a unique solution on a maximal time interval for each initial state, and it preserves nonnegativity and $\sum_m(s_{k,m}+i_{k,m})=1$ for each $k$:

$$
\frac{ds_{k,m}}{dt}=-F_{k,m}s_{k,m}+R_{k,m}i_{k,m}-\beta^s(k-m)s_{k,m}+\beta^s(k-m+1)s_{k,m-1}-\gamma^s m\,s_{k,m}+\gamma^s(m+1)s_{k,m+1},
$$

substituting the binomial ansatz $s_{k,m}\propto\binom{k}{m}q_s^m(1-q_s)^{k-m}$, $i_{k,m}\propto\binom{k}{m}q_i^m(1-q_i)^{k-m}$ yields the pair-approximation equations, and setting $q_s=q_i$ yields heterogeneous mean-field theory. The AME is an approximation of the stochastic dynamics on large locally tree-like networks; it is not claimed to be exact for the stochastic process.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. State-and-neighbourhood classes, the rates $F_{k,m}$, $R_{k,m}$ and the edge-class rates.
2. Local well-posedness on the set where edge-class denominators are positive, positivity and mass conservation.
3. Binomial closure to pair approximation and heterogeneous mean-field theory.

## Sources

- [J. P. Gleeson, *Binary-State Dynamics on Complex Networks: Pair Approximation and Beyond*, Physical Review X 3 (2013), 021004](https://doi.org/10.1103/PhysRevX.3.021004)
