# Quality differentiation relaxes price competition

In a duopoly that chooses costless qualities before competing in prices, both in pure strategies, firms differentiate maximally: separating qualities softens price competition, so both earn positive profits, whereas equal qualities would drive prices to cost.

**Setting.** A unit mass of consumers has taste parameters $\theta$ uniform on $[\theta_L,\theta_H]$ with $0\le\theta_L<\theta_H$ and $\theta_H>2\theta_L$. Each consumer buys exactly one unit (a covered market), and type $\theta$ buying quality $s$ at price $p$ obtains $\theta s-p$. Two firms first choose qualities in $[s_{\min},s_{\max}]$ with $0<s_{\min}<s_{\max}$ at zero cost, then choose pure nonnegative prices in every price subgame, with zero marginal cost; at equal qualities and equal prices each firm sells to half of the consumers.

**Theorem (Shaked and Sutton 1982, covered-market form).** For qualities $s_1<s_2$ with $\Delta=s_2-s_1$, the price subgame has the unique pure price equilibrium

$$
p_1^*=\frac{(\theta_H-2\theta_L)\Delta}{3},\qquad p_2^*=\frac{(2\theta_H-\theta_L)\Delta}{3},
$$

with profits

$$
\pi_1^*=\frac{(\theta_H-2\theta_L)^2\Delta}{9(\theta_H-\theta_L)},\qquad \pi_2^*=\frac{(2\theta_H-\theta_L)^2\Delta}{9(\theta_H-\theta_L)},
$$

while $s_1=s_2$ gives zero prices and profits. Up to relabeling, the unique subgame-perfect equilibrium with pure quality choices and pure prices has qualities $s_{\min}$ and $s_{\max}$, and both firms earn strictly positive profits. (If the firms may randomize over qualities, there is also an equilibrium in which both mix between the two endpoints. Random prices must be excluded: at equal qualities both firms earn any given $a>0$ if each charges more than $p$ with probability $\min\{1,a/p\}$.)

**Proof.** The indifferent type is $\theta^*=(p_2-p_1)/\Delta$, so demands are $(\theta^*-\theta_L)/(\theta_H-\theta_L)$ and $(\theta_H-\theta^*)/(\theta_H-\theta_L)$, linear in prices while $\theta^*\in[\theta_L,\theta_H]$. Profits are strictly concave in own price there; the first-order conditions give $p^*$, and $\theta^*=(\theta_H+\theta_L)/3$ lies in $(\theta_L,\theta_H)$ because $\theta_H>2\theta_L$. Both equilibrium profits are strictly increasing in $\Delta$, so the low-quality firm chooses $s_{\min}$ and the high-quality firm $s_{\max}$; equal qualities give homogeneous Bertrand competition, whose only pure equilibrium has zero prices and zero profit.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Shaked and Sutton (1982), Relaxing Price Competition Through Product Differentiation, Review of Economic Studies 49](https://doi.org/10.2307/2297136)
