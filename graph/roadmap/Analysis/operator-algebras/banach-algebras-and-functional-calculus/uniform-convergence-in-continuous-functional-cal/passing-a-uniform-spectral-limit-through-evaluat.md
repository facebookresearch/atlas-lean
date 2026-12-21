# Passing a uniform spectral limit through evaluation

Let $R$ be a commutative semiring with a metric, continuous addition and multiplication, and continuous involution. Let $A$ be a unital star ring with a topology and an $R$-algebra structure carrying a continuous functional calculus for a predicate $P$ on $A$. Fix $a\in A$, a filter $L$ on a set $X$, a family $F_x:R\to R$ for $x\in X$, and $f:R\to R$. If $F_x$ converges uniformly on the spectrum of $a$ to $f$ along $L$, and $F_x$ is eventually continuous there, then the calculus of $F_x$ at $a$ converges along $L$ to the calculus of $f$ at $a$. The spectrum consists of those scalars $r$ such that $r1_A-a$ is not invertible. The convergence statement does not require $P(a)$.

Source: Mathlib, [`tendsto_cfc_fun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Continuity.lean#L81 "tendsto_cfc_fun").
