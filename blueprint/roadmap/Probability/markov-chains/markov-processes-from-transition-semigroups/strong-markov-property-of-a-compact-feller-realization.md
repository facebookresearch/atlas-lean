# Strong Markov property of a compact Feller realization

Let $X$ be the càdlàg realization of a Feller semigroup $(T_t)_{t\geq 0}$ on a compact metric space $E$, with transition kernels $(K_t)$. Fix a starting distribution and use the corresponding mixture of path measures. Let $(\mathcal F_t)$ be the natural filtration of $X$, and write $\mathcal F_{t+}=\bigcap_{u>t}\mathcal F_u$. Then $X$ is strong Markov for the right-continuous filtration $(\mathcal F_{t+})$. For each almost surely finite stopping time $\tau$ of that filtration, $t\geq0$ and bounded Borel $f:E\to\mathbb R$,

$$\mathbb E[f(X_{\tau+t})\mid \mathcal F^+_\tau]=\int f(y)\,K_t(X_\tau,dy)\qquad\text{almost surely},$$

where $\mathcal F^+_\tau$ is the stopping-time sigma-algebra of $(\mathcal F_{t+})$. Iterating this identity gives the conditional finite-dimensional laws of the future process.

## Depends on

- [Càdlàg realization of a compact Feller semigroup](cadlag-realization-of-a-compact-feller-semigroup.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof

For a continuous $f$, write the kernel integral as $T_tf$. First extend the deterministic-time Markov identity from $\mathcal F_s$ to $\mathcal F_{s+}$. For $t>0$, choose $s_n\downarrow s$ with $s_n<s+t$. For any $A\in\mathcal F_{s+}$, use the deterministic-time identity at $s_n$ to test $f(X_{s+t})$ against $\mathbf 1_A$. Its conditional expectation at $s_n$ is $T_{s+t-s_n}f(X_{s_n})$. The operator term tends uniformly to $T_tf$ by strong continuity and the contraction semigroup law. Right continuity of $X$ and continuity of $T_tf$ give almost sure convergence of the evaluations to $T_tf(X_s)$. Bounded convergence proves the identity on $\mathcal F_{s+}$. The $t=0$ identity is measurability.

For a stopping time $\tau$ taking countably many values, decompose a test event $A\in\mathcal F^+_\tau$ over the values $s$ of $\tau$. Each $A\cap\{\tau=s\}$ is in $\mathcal F_{s+}$, so the deterministic-time identity applies on that piece. Sum the identities; boundedness ensures absolute convergence.

For an arbitrary almost surely finite $\tau$, round it up to the next point of the dyadic grid (allowing equality). The resulting countably valued stopping times $\tau_n$ decrease to $\tau$ and $\mathcal F^+_\tau\subseteq\mathcal F^+_{\tau_n}$. For each $s$, adaptedness makes $X_{\tau_n\wedge s}$ measurable with respect to $\mathcal F_{s+}$; by right continuity its limit $X_{\tau\wedge s}$ is too. On $\{\tau\le s\}$ this limit is $X_\tau$, so $X_\tau$ is $\mathcal F^+_\tau$-measurable. Right continuity also gives convergence at $\tau_n$ and $\tau_n+t$. Since $f$ and $T_tf$ are continuous and bounded, pass to the limit in the two expectations against $\mathbf 1_A$ for $A\in\mathcal F^+_\tau$. The resulting identity for continuous tests determines the two finite measures obtained by weighting the observation and the kernel by $\mathbf 1_A$, respectively. Thus it holds for bounded Borel tests as well. Apply it successively at $\tau$ and at the stopping times $\tau+t_i$ to obtain the conditional laws for finitely many future times.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), [Chapter 4, Theorem 2.7](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658) (the strong Markov conclusion for the right-continuous version of the natural filtration).
