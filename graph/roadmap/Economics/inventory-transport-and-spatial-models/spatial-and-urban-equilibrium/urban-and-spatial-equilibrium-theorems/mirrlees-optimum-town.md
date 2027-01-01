# Mirrlees unequal treatment in the optimum town

In the utilitarian optimum of a town of identical residents who commute to a centre, marginal utility of consumption is equalised but lot size rises with distance, so identical people at different locations receive different utility levels.

**Setting.** Locations are distances $x\ge 0$ from the centre with land density $L(x)>0$. There are $N>0$ identical residents with utility $u(c)+v(s)$, where $u,v$ are strictly increasing, strictly concave and continuously differentiable with $u'(0^+)=v'(0^+)=\infty$; commuting from $x$ costs $T(x)$ of the consumption good, with $T$ strictly increasing and $T(0)=0$; total resources are $Y>0$. A planner chooses an occupied interval $[0,\bar x]$, densities $n(x)>0$, consumption $c(x)$ and lots $s(x)$ to maximise

$$
\int_0^{\bar x}n(x)\big(u(c(x))+v(s(x))\big)\,dx
$$

subject to $n(x)s(x)\le L(x)$, $\int_0^{\bar x}n(x)\,dx=N$ and $\int_0^{\bar x}n(x)\big(c(x)+T(x)\big)\,dx\le Y$, with $T(\bar x)$ below available resources per resident.

**Theorem (Mirrlees 1972).** At an optimum with $\bar x>0$, consumption $c(x)$ is constant almost everywhere on $[0,\bar x]$ while lot size $s(x)$ agrees almost everywhere on $(0,\bar x)$ with a strictly increasing function of $x$. So there is a null set outside which any two distances $0<x<y<\bar x$ satisfy $s(x)<s(y)$ and $u(c(x))+v(s(x))<u(c(y))+v(s(y))$ (values at single points change no integral): the utilitarian optimum treats identical residents unequally. The increasing function need not have a finite limit at $\bar x$.

## Expansion

- Pointwise first-order conditions give $u'(c(x))=\mu$, the multiplier on resources, so $c$ is constant.
- The optimal lot size satisfies $v'(s(x))=r(x)$, where $r(x)$ is the shadow value of land at $x$.
- Optimality of the density gives $u(c)+v(s(x))-\mu(c+T(x))-r(x)s(x)=\kappa$ for a constant $\kappa$, and hence $v(s(x))-s(x)v'(s(x))$ equals a constant plus $\mu T(x)$. The map $s\mapsto v(s)-sv'(s)$ is strictly increasing by strict concavity. Therefore lot size has a strictly increasing representative on $(0,\bar x)$ and the utility comparison holds for any two distances outside a null set, without differentiating $T$ or the shadow rent.

## Depends on

- [Monocentric city model](monocentric-city-model.md)

## Proof depends on

- [Monocentric city model](monocentric-city-model.md)

## Sources

- Mirrlees, J. A. (1972). The optimum town. Swedish Journal of Economics 74(1), 114–135. [doi:10.2307/3439013](https://doi.org/10.2307/3439013)
