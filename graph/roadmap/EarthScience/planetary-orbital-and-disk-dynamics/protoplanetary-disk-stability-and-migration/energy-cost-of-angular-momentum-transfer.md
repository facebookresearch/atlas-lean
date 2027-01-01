# Energy released by an outward transfer of angular momentum

On an open interval $J$ of positive radii let $\Phi$ be the $C^2$ midplane potential per unit mass. Suppose $\Phi'>0$. Define the circular frequency $\Omega(r)=\sqrt{\Phi'(r)/r}$, specific angular momentum $h(r)=r^2\Omega(r)$ and specific orbital energy

$$
E(r)=\Phi(r)+\tfrac12 r^2\Omega(r)^2.
$$

Assume $h'>0$ and $\Omega$ strictly decreasing on $J$. Two masses $m_1,m_2>0$ initially on circular orbits of radii $r_1<r_2$ end on circular orbits of radii $s_1<r_1$ and $s_2>r_2$, all in $J$. Suppose the angular momentum exchanged is

$$
L=m_1(h(r_1)-h(s_1))=m_2(h(s_2)-h(r_2))>0.
$$

Their loss of orbital energy satisfies the strict bounds

$$
L(\Omega(r_1)-\Omega(r_2))
<\sum_{i=1}^2 m_i(E(r_i)-E(s_i))
<L(\Omega(s_1)-\Omega(s_2)).
$$

## Depends on

- [The fixed-momentum Hessian and planar decoupling of circular orbits](the-fixed-momentum-hessian-and-planar-decoupling-of-circular-orbits.md)

## Proof depends on

- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

The main result is derived here. The following credits are for definitions and conventions only.

- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §II, p. 2, (1)–(2) and the angular momentum exchange convention; §III.A.1, (98) and (102), p. 14][armitage2022diskv1].
- [G. I. Ogilvie, *Astrophysical fluid dynamics*, arXiv:1604.03835v1 (2016), §2.5, p. 6, (2.10), potential convention][ogilvie2016afdv1].

[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
[ogilvie2016afdv1]: https://arxiv.org/abs/1604.03835v1
