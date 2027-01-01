# Invariance of omega-limit sets under a flow

Let $T$ be an additive monoid equipped with a topology, $X$ a topological space and $\Phi:T\times X\to X$ a jointly continuous map satisfying $\Phi(0,x)=x$ and $\Phi(s+t,x)=\Phi(s,\Phi(t,x))$ for all $s,t\in T$ and $x\in X$. Let $F$ be a filter on $T$ such that for every $s\in T$ and $U\in F$ the set $\{t\in T:s+t\in U\}$ belongs to $F$.

For any $A\subseteq X$, define

$$
\omega_F(A)=\bigcap_{U\in F}\overline{\{\Phi(t,x):t\in U,\ x\in A\}}.
$$

Then $\Phi(s,y)\in\omega_F(A)$ for every $s\in T$ and every $y\in\omega_F(A)$.

## Sources

- Mathlib, [`Flow.isInvariant_omegaLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/OmegaLimit.lean#L308 "Flow.isInvariant_omegaLimit").
