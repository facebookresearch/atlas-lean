# Hotelling linear city

The Hotelling linear city is the canonical model of horizontal differentiation: consumers spread uniformly on a segment each buy one unit from whichever of two firms offers the lower price plus travel cost, so firms' locations shape how fiercely they compete in prices.

**Setting.** A unit mass of consumers is uniformly distributed on $[0,1]$; each buys exactly one unit (inelastic demand, as in Hotelling). Two firms with constant marginal cost $c\ge 0$ are located at $x_1=a$ and $x_2=1-b$ with $a,b\ge 0$ and $a+b\le 1$, so firm 1 is weakly to the left. Travel to distance $d$ costs $\tau(d)$, where either $\tau(d)=td$ (linear transport) or $\tau(d)=td^2$ (quadratic transport), with $t>0$.

**Definition (Hotelling linear city).** Given prices $(p_1,p_2)$, a consumer at $x$ faces delivered prices $p_k+\tau(|x-x_k|)$ and buys from the firm with the lower delivered price; on the set of indifferent consumers demand is split equally. Let $D_k(p_1,p_2)$ be the resulting mass served by firm $k$ and

$$
\pi_k(p_1,p_2)=(p_k-c)\,D_k(p_1,p_2),\qquad k=1,2 .
$$

A *price equilibrium* for fixed locations is a pure Nash equilibrium of the game with payoffs $\pi_k$ on $p_k\ge 0$. The *location-then-price game* has firm 1 choose $a$ and firm 2 choose $b$ first, subject to $a+b\le1$ and without relabelling the firms afterwards; they observe the locations, then play the price game; its solution concept is subgame-perfect equilibrium. If $a+b=1$ the firms coincide and the price game is homogeneous Bertrand.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Hotelling (1929), Stability in Competition, Economic Journal 39](https://doi.org/10.2307/2224214)
