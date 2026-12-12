# Weil stochastic bubbles and confidence

In an overlapping-generations exchange economy, money that keeps its value each period with probability $\pi$ and otherwise collapses forever can be valued in a stationary equilibrium exactly when confidence $\pi$ exceeds the autarky interest factor.

**Setting.** Population is constant. Each consumer lives two periods with endowment $(e_1,e_2)$, $e_1>0$, $e_2\ge0$, and utility $u(c_1)+v(c_2)$ with $u,v$ strictly increasing, strictly concave and $C^1$, $u'(c)\to\infty$ as $c\to0^+$, and $v'(e_2)<\infty$. A fixed money stock is a pure [Rational bubble](rational-bubble.md): while confidence lasts, real balances per young are a constant $m$; each period confidence survives with probability $\pi\in(0,1]$, and otherwise money becomes worthless forever. The autarky interest factor is $\bar R=u'(e_1)/v'(e_2)$.

**Theorem (Weil 1987).** A stationary stochastic monetary equilibrium with $m\in(0,e_1)$ exists if and only if $\pi>\bar R$, and then $m$ is unique. It solves

$$
u'(e_1-m)=\pi\,v'(e_2+m).
$$

**Proof.** Money pays $m$ next period with probability $\pi$ and $0$ otherwise, giving the first-order condition above. The map $g(m)=\pi v'(e_2+m)-u'(e_1-m)$ is strictly decreasing on $[0,e_1)$ and tends to $-\infty$ as $m\to e_1$, so it has a root in $(0,e_1)$ iff $g(0)>0$, i.e. iff $\pi v'(e_2)>u'(e_1)$; the root is unique by monotonicity.

## Depends on

- [Rational bubble](rational-bubble.md)

## Proof depends on

- [Rational bubble](rational-bubble.md)

## Sources

- [Weil (1987), Confidence and the Real Value of Money in an Overlapping Generations Economy, Quarterly Journal of Economics 102(1), 1-22](https://doi.org/10.2307/1884677)
