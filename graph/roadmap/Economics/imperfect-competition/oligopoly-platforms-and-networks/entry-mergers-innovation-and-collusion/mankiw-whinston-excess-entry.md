# Mankiw-Whinston business-stealing excess entry

In a homogeneous-good oligopoly with set-up costs, if entry steals business from incumbents and price never falls below marginal cost, the free-entry number of firms is at least the welfare-maximizing number minus one: free entry can fall short of the optimum by at most one firm.

**Setting.** Inverse demand $P$ is continuous and strictly decreasing. Each firm has a convex, differentiable variable cost $c(q)$ with $c(0)=0$, and pays set-up cost $K>0$. With $n$ firms the symmetric post-entry equilibrium has per-firm output $q_n>0$ and total output $Q_n=nq_n$. Gross profit is $\pi(n)=P(Q_n)q_n-c(q_n)$ and welfare is

$$
W(n)=\int_0^{Q_n}P(s)\,ds-n\,c(q_n)-nK .
$$

**Theorem (Mankiw and Whinston 1986).** Assume for all $n\ge 1$: (A1) $Q_{n+1}\ge Q_n$; (A2) $q_{n+1}<q_n$ (business stealing); (A3) $P(Q_n)\ge c'(q_n)$; and that $\pi(n)$ is nonincreasing. Let $n^e\ge 1$ be the free-entry number of firms and $n^*\in\arg\max_{n\in\mathbb{N}}W(n)$. Then

$$
n^e\ge n^*-1 .
$$

**Key inequality.** Under (A1)-(A3) and convexity, for every $n\ge 2$,

$$
W(n)-W(n-1)\le\pi(n-1)-K .
$$

## Depends on

- [Free-entry oligopoly equilibrium](free-entry-oligopoly-equilibrium.md)

## Proof depends on

- [Free-entry oligopoly equilibrium](free-entry-oligopoly-equilibrium.md)

## Expansion

- Bound the integral: since $P$ is decreasing and $Q_n\ge Q_{n-1}$, $\int_{Q_{n-1}}^{Q_n}P\le P(Q_{n-1})(Q_n-Q_{n-1})$.
- Use $Q_n-Q_{n-1}-q_{n-1}=n(q_n-q_{n-1})$ to get $W(n)-W(n-1)-\pi(n-1)+K\le n\int_{q_n}^{q_{n-1}}\big(c'(q)-P(Q_{n-1})\big)dq$.
- Convexity gives $c'(q)\le c'(q_{n-1})\le P(Q_{n-1})$ on $[q_n,q_{n-1}]$ by (A3), so the right side is at most zero.
- For $n\ge n^e+2$, monotonicity gives $\pi(n-1)-K\le\pi(n^e+1)-K<0$, so $W$ strictly decreases beyond $n^e+1$ and $n^*\le n^e+1$.

## Sources

- N. Gregory Mankiw and Michael D. Whinston, Free entry and social inefficiency, RAND Journal of Economics 17(1) (1986), 48-58: [doi:10.2307/2555627](https://doi.org/10.2307/2555627)
