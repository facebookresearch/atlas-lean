# Exponential correction to the elastic resolvent

Fix $\kappa,\alpha>0$ and a bounded continuous real function $f$ vanishing
at infinity on the split line $G=(-\infty,0^-]\cup[0^+,\infty)$.
Let $u=G_\alpha f$ and $v=G^{\mathrm{el}}_\alpha f$ be the snapping out and
elastic resolvents with parameter $\kappa$. Write $a=\sqrt{2\alpha}$ and
$\beta(f)=v(0^+)+v(0^-)$. Then for each $x\in G$,

$$
u(x)=v(x)+\frac{\kappa}{2a}e^{-a|x|}\beta(f).
$$

With reflection $x\mapsto -x$ interchanging $0^+$ and $0^-$, the sum and
difference are

$$
\begin{aligned}
u(x)+u(-x)&=v(x)+v(-x)+\frac{\kappa}{a}e^{-a|x|}\beta(f),\\
u(x)-u(-x)&=v(x)-v(-x).
\end{aligned}
$$

## Depends on

- [Discounted occupation for the elastic and snapping out processes](discounted-occupation-before-and-after-rebirth.md)

## Proof depends on

- [First-rebirth equation for the snapping out resolvent](first-rebirth-equation-for-the-resolvent.md)

## Sources

- Antoine Lejay, [*The snapping out Brownian motion*](https://arxiv.org/abs/1606.08230v1), IMS electronic reprint, arXiv:1606.08230v1 (27 June 2016), §4, proof of Proposition 1, p. 7, the passage from (8) to (9) and identities (10)–(11).
