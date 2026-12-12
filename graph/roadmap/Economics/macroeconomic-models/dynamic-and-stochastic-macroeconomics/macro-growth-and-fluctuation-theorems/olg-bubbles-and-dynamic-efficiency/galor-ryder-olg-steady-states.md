# Galor-Ryder existence and stability in Diamond OLG

In Diamond's overlapping-generations model with general preferences and technology, a positive steady state need not exist and may be multiple; growth of the equilibrium map near zero gives existence, and concavity of that map gives a unique, globally stable positive steady state.

**Setting.** Use the Diamond economy without debt: population factor $1+n>0$, neoclassical $f$ with Inada conditions and full depreciation, $w(k)=f(k)-kf'(k)$, and saving $s(w,R)\in[0,w]$ with $s_w>0$, from a strictly quasi-concave utility with normal goods. A perfect-foresight equilibrium satisfies

$$
(1+n)k_{t+1}=s\big(w(k_t),f'(k_{t+1})\big).
$$

Assume $(1+n)-s_R f''(k)>0$ for all $k>0$, so that this relation defines a continuous map $k_{t+1}=\phi(k_t)$ on $(0,\infty)$.

**Theorem (Galor and Ryder 1989).**

1. If $\liminf_{k\to0^+}\phi(k)/k>1$, a steady state $k^*>0$ with $\phi(k^*)=k^*$ exists.
2. If moreover $\phi$ is strictly concave on $(0,\infty)$, the positive steady state is unique and $k_t\to k^*$ from every $k_0>0$.
3. Without such conditions existence fails in general: there are economies satisfying all standing assumptions with $\phi(k)<k$ for every $k>0$, so $k_t\to0$, and economies with several positive steady states.

## Expansion

- Since $s\le w$, $\phi(k)\le w(k)/(1+n)$ and $w(k)/k\to0$ as $k\to\infty$, so $\phi(k)<k$ for large $k$; the intermediate value theorem gives part 1.
- Strict concavity with $\phi\ge0$ makes $\phi(k)/k$ strictly decreasing, so the fixed point is unique, with $\phi(k)>k$ below and $\phi(k)<k$ above it.
- Monotonicity of $\phi$, from $s_w>0$, then gives monotone convergence; part 3 uses explicit utility and production examples.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Galor and Ryder (1989), Existence, uniqueness, and stability of equilibrium in an overlapping-generations model with productive capital, Journal of Economic Theory 49(2), 360-375](https://doi.org/10.1016/0022-0531(89)90088-4)
