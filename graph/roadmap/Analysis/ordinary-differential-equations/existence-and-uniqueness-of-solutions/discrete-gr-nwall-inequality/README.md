# Discrete Grönwall inequality

Let $u,b,c$ be real sequences, $u_{n_0}≥0$, and assume for each $k≥n_0$ that $c_k,b_k≥0$ and $u_{k+1}≤(1+c_k)u_k+b_k$. For all $n≥n_0$, $u_n≤(u_{n_0}+∑_{k=n_0}^{n-1}b_k)\exp(∑_{k=n_0}^{n-1}c_k)$. The sequences are indexed by natural numbers. The initial index $n_0$ is natural; the two sums are empty when $n=n_0$.

## Idea

Each step can amplify previous errors and add a new one. Bounding the product of the amplification factors by an exponential makes a single estimate cover all steps.

## Statements

- [Exponential control for an inhomogeneous recurrence](exponential-control-for-an-inhomogeneous-recurre.md) (`discrete_gronwall`)

## In Mathlib

- [The bound used in continuous-time Grönwall estimates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Gronwall.lean#L43 "gronwallBound") (`Analysis/ODE/Gronwall`)
