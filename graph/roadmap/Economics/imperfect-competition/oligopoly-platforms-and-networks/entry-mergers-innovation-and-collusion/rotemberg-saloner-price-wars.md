# Rotemberg-Saloner price wars during booms

When colluding price-setters observe i.i.d. demand shocks, the temptation to undercut is greatest in booms, so the best collusive equilibrium caps industry profit and prices fall below monopoly levels exactly in high-demand states.

**Setting.** $n\ge 2$ firms with constant marginal cost $c$ play repeated Bertrand competition with discount factor $\delta$. Each period a state $a$ is drawn i.i.d. from a finite set and observed before pricing. Demand $D(p,a)$ is strictly increasing in $a$; $(p-c)D(p,a)$ is continuous and single-peaked in $p$ with maximum $\pi^m(a)>0$ at $p^m(a)$, and $\pi^m$ is strictly increasing. Deviations are punished by Bertrand reversion.

**Theorem (Rotemberg and Saloner 1986).** Let $\kappa=\delta/\big((1-\delta)(n-1)\big)$ and assume $\delta>(n-1)/n$, so $\kappa>1$. The equation

$$
K=\kappa\,\mathbb{E}\big[\min\{\pi^m(a),K\}\big]
$$

has a unique positive solution $K^*$. The most profitable symmetric equilibrium yields industry profit $\Pi(a)=\min\{\pi^m(a),K^*\}$. In states with $\pi^m(a)>K^*$, the price is the root $p(a)<p^m(a)$ of $(p-c)D(p,a)=K^*$, and $p(a)$ is strictly decreasing in $a$ on those states.

## Depends on

None.

## Proof depends on

None.

## Expansion

- A deviator captures the whole market and then earns zero forever, so in state $a$ the constraint $(1-\delta)\Pi(a)\le(1-\delta)\Pi(a)/n+\delta\,\mathbb{E}[\Pi]/n$ reduces to $\Pi(a)\le\kappa\,\mathbb{E}[\Pi]$.
- Maximizing expected profit state by state under this common cap gives $\Pi(a)=\min\{\pi^m(a),K\}$ with $K=\kappa\,\mathbb{E}[\Pi]$, which is the displayed fixed-point equation.
- The map $g(K)=\kappa\,\mathbb{E}[\min\{\pi^m(a),K\}]$ is concave, nondecreasing and bounded with $g(0)=0$ and slope $\kappa>1$ near zero, so it has a unique positive fixed point.
- Where the cap binds, demand increasing in $a$ makes the lower root of $(p-c)D(p,a)=K^*$ strictly decreasing in $a$.

## Sources

- Julio J. Rotemberg and Garth Saloner, A supergame-theoretic model of price wars during booms, American Economic Review 76(3) (1986), 390-407. Working-paper version: [A Supergame-Theoretic Model of Business Cycles and Price Wars During Booms, NBER Working Paper 1412](https://doi.org/10.3386/w1412)
