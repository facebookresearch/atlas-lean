# Stahl oligopoly pricing with sequential search

When some consumers know all prices and the rest search sequentially at a cost, oligopolists randomize prices: in a symmetric equilibrium prices have an atomless distribution that collapses to marginal cost when everyone shops and to the monopoly price when nobody does. The equilibrium is unique if the expected saving from one more search, at the highest price charged, rises with that price.

**Setting.** $n\ge 2$ firms with constant marginal cost $c$; each consumer has continuous downward-sloping demand $D(p)$, and $(p-c)D(p)$ is strictly increasing on $[c,p^m]$, where $p^m$ is the unique monopoly price. (A unique monopoly price alone would allow gaps in the support.) A fraction $\mu\in(0,1)$ are shoppers who buy at the lowest price. The others observe the price of one firm, chosen uniformly at random, free of charge and pay $s>0$ for each additional sequential search; recall is free.

**Theorem (Stahl 1989).** There is no pure-strategy equilibrium. There is a symmetric equilibrium. In every symmetric equilibrium the price distribution $F_\mu$ is continuous with support $[\underline p,\rho]$, where

$$
\rho=\min\{p^m,r\},
$$

$r$ is the searchers' reservation price ($r=\infty$ if at the search cost $s$ no price makes a further search worthwhile), and searchers buy at the first firm visited. Moreover $F_\mu$ converges weakly to the point mass at $c$ as $\mu\to 1$ and to the point mass at $p^m$ as $\mu\to 0$.

**Uniqueness.** Put $R(p)=(p-c)D(p)$ and $A=\frac{1-\mu}{n\mu}$. For $\rho\in(c,p^m]$ let

$$
F_\rho(p)=\max\Big\{0,\ 1-\Big[A\Big(\frac{R(\rho)}{R(p)}-1\Big)\Big]^{1/(n-1)}\Big\}\quad(c<p\le\rho),\qquad B(\rho)=\int_c^\rho D(p)\,F_\rho(p)\,dp .
$$

If $B$ is strictly increasing, the symmetric equilibrium is unique. For this it suffices that $D$ is continuously differentiable and $-(p-c)D'(p)/D(p)$ is nondecreasing on $[c,p^m)$. Without such a condition there can be several symmetric equilibria.

## Depends on

- [Clearinghouse model of price dispersion](clearinghouse-price-dispersion-model.md)

## Proof depends on

- [Clearinghouse model of price dispersion](clearinghouse-price-dispersion-model.md)

## Expansion

- A common price above $c$ is undercut to win the shoppers; price $c$ is beaten by selling only to captive searchers at a higher price.
- In a symmetric mixed equilibrium searchers never search beyond the first firm when all prices lie below $r$, which pins the upper bound at $\min\{p^m,r\}$.
- Profit indifference across the support gives $F_\mu$ in closed form, as $F_\mu=F_\rho$ with the upper end $\rho$ of the support; atoms are ruled out by undercutting.
- The reservation price $r$ solves the searchers' indifference condition given $F_\mu$, closing the fixed point. A searcher who holds the price $\rho$ expects to save $B(\rho)$ by one more search. So $F_\rho$ is an equilibrium distribution exactly if $B(\rho)=s$, or $\rho=p^m$ and $B(p^m)\le s$. Since $B$ is continuous and tends to $0$ as $\rho\to c$, such a $\rho$ exists; if $B$ is strictly increasing, it is unique.
- For the sufficient condition put $\eta(p)=-(p-c)D'(p)/D(p)$, which is below $1$ on $[c,p^m)$ if it is nondecreasing, because $R'=(1-\eta)D$ and $R$ is strictly increasing. The substitution $R(p)=yR(\rho)$ turns $B(\rho)$ into $R(\rho)$ times the integral over $y\in(0,1)$ of a function of $y$ alone divided by $1-\eta(p)$, where $p$ increases with $\rho$ for each $y$.
- An example with at least three symmetric equilibria: $n=2$, $c=0$, $\mu=\frac1{21}$, $s=0.3$, and $D(p)$ equal to $2-p$ on $[0,1]$, $0.01+0.99/p$ on $[1,2]$, $0.505-0.01(p-2)$ on $[2,3]$ and $0.495\,e^{-(p-3)}$ beyond. Here $R$ is strictly increasing up to $p^m=3$, but $B(2)>s>B(3)$. So $B(\rho)=s$ has a solution below $2$ and one between $2$ and $3$, and $\rho=3$ is an equilibrium too.
- The limits hold for every choice of symmetric equilibria. As $\mu\to1$, $A\to0$ and $F_\rho(p)\to1$ for every $p>c$. As $\mu\to0$, $A\to\infty$, the support shrinks to its upper end and $B$ tends to $0$ uniformly in $\rho$, so $B<s$ and $\rho=p^m$ for small $\mu$.

## Sources

- Dale O. Stahl II, Oligopolistic pricing with sequential consumer search, American Economic Review 79(4) (1989), 700-712.
- Related later paper by the same author: [Oligopolistic pricing with heterogeneous consumer search, International Journal of Industrial Organization 14 (1996), 243-268](https://doi.org/10.1016/0167-7187(94)00474-9)
