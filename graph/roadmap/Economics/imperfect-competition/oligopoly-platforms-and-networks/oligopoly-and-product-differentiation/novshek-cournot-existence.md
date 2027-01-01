# Novshek existence of Cournot equilibrium

Novshek's theorem gives a classical sufficient condition for a pure Cournot equilibrium with general demand: each firm's marginal revenue must fall when rivals' total output rises. No concavity of demand, convexity of costs or symmetry of firms is required.

**Setting.** Consider the $n$-firm Cournot game. Assume there is $\bar Q>0$ with $P(Q)=0$ for $Q\ge\bar Q$, $P$ continuous on $[0,\infty)$, and $P$ twice continuously differentiable with $P'<0$ on $[0,\bar Q)$. Each cost $C_i$ is nondecreasing and lower semicontinuous.

**Theorem (Novshek 1985).** If

$$
P'(Q)+Q\,P''(Q)\le 0\qquad\text{for all }Q\in[0,\bar Q),
$$

then the Cournot game has a pure-strategy Cournot equilibrium.

The condition is equivalent to $P'(q+Q_{-i})+qP''(q+Q_{-i})\le 0$ whenever $q+Q_{-i}<\bar Q$, that is, marginal revenue is nonincreasing in rivals' aggregate output.

## Expansion

- Restrict each strategy set to $[0,\bar Q]$: any output above $\bar Q$ is weakly dominated by zero. Use decreasing differences only on segments where the price is positive; there extremal best replies are nonincreasing in the rivals' output. On the zero-price branch select the best reply $0$: with zero cost every output in $[0,\bar Q]$ is a best reply there, so the largest one jumps up at the choke quantity. Across the choke price decreasing differences fail: for $P(Q)=\max(1-Q,0)$ and zero cost, raising $q$ from $0.6$ to $0.7$ changes profit by $-0.03$ at rival output $0$ and by $0$ at rival output $1$.
- For a total $Q$ call $q_i$ compatible if it is a best reply to $Q-q_i$. An equilibrium is a total $Q^*$ that is the sum of compatible outputs. The compatible outputs of a firm need not form one curve with only downward jumps in $Q$, so an intermediate-value argument for their sum does not suffice. For $P(Q)=\max(1-Q,0)$, $C(0)=0$ and $C(q)=\frac4{25}$ for $q>0$, only $0$ is compatible for $Q$ just below $\frac12$, but at $Q=\frac12$ both $0$ and $\frac12$ are, so the largest compatible output jumps up. With two such firms the equilibrium at $Q=\frac12$ consists of the outputs $\frac12$ and $0$.
- Find compatible best replies on a grid first. Let $b_i(z)$ be the largest best reply of firm $i$ to the rivals' output $z$ within $[0,\bar Q-z]$ for $z<\bar Q$, and $b_i(z)=0$ for $z\ge\bar Q$. By the first step it is nonincreasing in $z$. Divide $[0,\bar Q]$ into $m$ equal steps. For an integer $Z\ge0$ let $r_i(Z)$ be the reply $b_i$ to $Z$ steps of rivals' output, rounded down to a number of steps. For $k=1,\dots,m$ let $\theta_{ik}$ be $\frac12$ plus the largest integer $Z\le(n-1)m$ with $r_i(Z)\ge k$, or $-\frac12$ if there is none, and maximize over the integers $0\le a_i\le m$

    $$
    \sum_i\sum_{k=1}^{a_i}\theta_{ik}-\sum_{i<j}a_ia_j .
    $$

    Raising $a_i$ from $k-1$ to $k$ changes this by $\theta_{ik}-Z_i$ with $Z_i=\sum_{j\ne i}a_j$, which is positive for $k\le r_i(Z_i)$ and negative for $k>r_i(Z_i)$. So at a maximizer $a_i=r_i(Z_i)$ for every $i$.
- Let $m\to\infty$ along a subsequence for which the outputs of the maximizers converge. Each output differs by at most one step from an exact best reply to the other outputs. The best-reply graph is closed, because $P$ is continuous and the costs are lower semicontinuous, so the limit consists of best replies to each other; its total is $Q^*$.
- Lower semicontinuity of costs gives existence of maximizers and closes the argument.

## Depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Proof depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Sources

- [Novshek (1985), On the Existence of Cournot Equilibrium, Review of Economic Studies 52](https://doi.org/10.2307/2297471)
