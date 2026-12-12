# Lucas tree equilibrium asset price function

In a representative-agent exchange economy whose single tree pays Markov dividends, with bounded, increasing, strictly concave utility and a discount factor below one, the Euler equation has a unique continuous equilibrium price function, the fixed point of a contraction.

**Setting.** Dividends $d_t$ form a Markov chain on a compact set $Z\subset(0,\infty)$ with a Feller transition kernel $F(dz'\mid z)$. The agent has utility $u:[0,\infty)\to\mathbb{R}$, bounded, continuously differentiable on $(0,\infty)$ with $u'>0$ and strictly concave, and discount factor $\beta\in(0,1)$. In equilibrium consumption equals the dividend, and the price $p(z)$ of the tree satisfies the Euler equation with [stochastic discount factor](stochastic-discount-factor.md) $\beta u'(z')/u'(z)$:

$$
u'(z)\,p(z)=\beta\int_Zu'(z')\big(p(z')+z'\big)\,F(dz'\mid z),\qquad z\in Z.
$$

**Theorem (Lucas 1978).** There is a unique continuous $p:Z\to\mathbb{R}$ solving the Euler equation. It is $p=g/u'$, where $g$ is the unique fixed point in $C(Z)$ of the map $(Tg)(z)=\beta\int_Z(g(z')+u'(z')z')\,F(dz'\mid z)$, a contraction of modulus $\beta$ in the supremum norm, and

$$
p(z)=\frac{1}{u'(z)}\sum_{k=1}^\infty\beta^kE\big[u'(d_{t+k})\,d_{t+k}\mid d_t=z\big].
$$

## Depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Proof depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Sources

- [Lucas, Asset prices in an exchange economy (1978)](https://doi.org/10.2307/1913837)
