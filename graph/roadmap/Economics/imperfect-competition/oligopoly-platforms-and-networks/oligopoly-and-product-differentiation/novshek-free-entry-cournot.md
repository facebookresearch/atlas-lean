# Novshek free-entry Cournot convergence to competition

Novshek shows that Cournot competition with free entry approximates perfect competition when firms are small: the price in every free-entry equilibrium converges to minimum average cost as efficient scale shrinks relative to demand. Such equilibria exist when efficient scale is small, if costs consist of a fixed cost and a convex variable cost; a unique minimum of average cost alone does not suffice.

**Setting.** Inverse demand $P$ is continuous and nonincreasing on $[0,\infty)$, with $P(Q)=0$ for $Q$ large and $P$ twice continuously differentiable and strictly decreasing where positive. A base cost function $C$ has $C(0)=0$ and average cost $C(q)/q$ with a unique minimum value $m^*>0$ at $q=1$, and $P(0)>m^*$. For a scale parameter $\varepsilon>0$, every potential firm has cost $C_\varepsilon(q)=\varepsilon\,C(q/\varepsilon)$, so efficient scale is $\varepsilon$ and minimum average cost is $m^*$. Let $Q^*=\max\{Q:P(Q)\ge m^*\}$ be competitive output.

**Definition (free-entry Cournot equilibrium).** A number $n$ of active firms and outputs $q_1,\dots,q_n>0$ form a free-entry Cournot equilibrium if the outputs are a Cournot equilibrium of the $n$-firm game and no additional firm can earn positive profit by entering against them.

**Theorem (Novshek 1980, convergence part).** As $\varepsilon\to 0$, the price of every free-entry Cournot equilibrium converges to $m^*$ and total output converges to $Q^*$.

**Theorem (existence for small $\varepsilon$).** Suppose moreover that $P'(Q^*)<0$ and that $C(q)=F+v(q)$ for $q>0$, where $F>0$, $v(0)=0$ and $v$ is convex and twice continuously differentiable. Then there is $\bar\varepsilon>0$ such that for every $\varepsilon\in(0,\bar\varepsilon)$ a free-entry Cournot equilibrium exists, and it can be chosen symmetric.

Without further assumptions on costs existence can fail. Take $P(Q)=\max(2-Q,0)$, $C(0)=0$ and $C(u)=u(1+g(u))$ for $u>0$, where $g(1)=0$, $g(a/b)=1/b$ at every other positive rational in lowest terms and $g=1$ at irrational numbers. Against a rival total $z<1$ a positive output can be a best reply only if $(1-z)/2=\varepsilon$. So all active firms produce $\varepsilon$ and $(n+1)\varepsilon=1$, which is impossible for irrational $\varepsilon$.

## Expansion

- Existence, best replies: choose $\delta\in(0,Q^*)$ with $P'(Q)+qP''(Q)<0$ for $Q\in[Q^*-\delta,Q^*]$ and $q\in[0,\delta]$. Let the rivals of a firm produce $z\in[Q^*-\delta,Q^*)$ in total. An output $q$ with $z+q>Q^*$ brings a loss, since the price is below $m^*$. For $0<q\le Q^*-z$ the profit $qP(z+q)-\varepsilon C(q/\varepsilon)$ is strictly concave in $q$, and it increases at small $q$ because $P(z)\ge m^*=v'(1)>v'(0)$. So there is one best positive output $b(z)$. (Against $z\ge Q^*$ every positive output brings a loss.)
- Existence, entry: a firm enters if its best profit from a positive output is positive. For $\varepsilon\le\delta$ this best profit is nonnegative at $z=Q^*-\varepsilon$, where $q=\varepsilon$ breaks even, falls strictly in $z$ and is negative near $Q^*$. Let $\bar z\in[Q^*-\varepsilon,Q^*)$ be the total at which it is zero. Against a total of at least $\bar z$ no firm can enter with a positive profit, and $b(\bar z)\le Q^*-\bar z\le\varepsilon$. On $[Q^*-\delta,\bar z]$ the best output is below $Q^*-z$: at $q=Q^*-z$ the profit is negative if $q<\varepsilon$, and the marginal profit is negative if $q\ge\varepsilon$, since $v'(q/\varepsilon)\ge v'(1)=m^*$. So the first-order condition holds and gives $b'\in(-1,0)$, and $z/b(z)$ is continuous and strictly increasing there.
- Existence, number of firms: let $n$ be the integer with $n-1\le\bar z/b(\bar z)<n$. For $2\varepsilon\le\delta$ one has $(Q^*-\delta)/b(Q^*-\delta)\le\bar z/b(\bar z)-1<n-1$, so there is $z\in[Q^*-\delta,\bar z]$ with $z=(n-1)b(z)$. The outputs $b(z)$ of $n$ firms are a Cournot equilibrium, and their total $nb(z)\ge nb(\bar z)>\bar z$ keeps further firms out.
- The price is at least $m^*$, since an active firm could produce nothing instead. A new firm producing $\varepsilon$ must not gain, so $P(Q+\varepsilon)\le m^*$; this gives $Q\ge Q^*-\varepsilon$ and bounds the price from above within a margin vanishing with $\varepsilon$.
- Conclude convergence of price to $m^*$ and output to $Q^*$.

## Depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Proof depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Sources

- [Novshek (1980), Cournot Equilibrium with Free Entry, Review of Economic Studies 47](https://doi.org/10.2307/2297299)
