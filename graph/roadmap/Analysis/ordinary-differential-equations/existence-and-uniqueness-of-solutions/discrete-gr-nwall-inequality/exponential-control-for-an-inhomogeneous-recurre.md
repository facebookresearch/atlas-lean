# Exponential control for an inhomogeneous recurrence

Let $u,b,c$ be real sequences, $u_{n_0}≥0$, and assume for each $k≥n_0$ that $c_k,b_k≥0$ and $u_{k+1}≤(1+c_k)u_k+b_k$. For all $n≥n_0$, $u_n≤(u_{n_0}+∑_{k=n_0}^{n-1}b_k)\exp(∑_{k=n_0}^{n-1}c_k)$. The sequences are indexed by natural numbers. The initial index $n_0$ is natural; the two sums are empty when $n=n_0$.

Source: Mathlib, [`discrete_gronwall`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/DiscreteGronwall.lean#L80 "discrete_gronwall").
