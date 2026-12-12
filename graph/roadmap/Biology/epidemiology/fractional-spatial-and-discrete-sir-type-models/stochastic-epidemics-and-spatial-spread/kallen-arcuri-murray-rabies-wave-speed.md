# Källén–Arcuri–Murray traveling wave of rabies in foxes

In the rabies model with immobile susceptible foxes and diffusing rabid foxes, an epizootic front of speed $c$ requires $rS_0>a$ and $c\ge 2\sqrt{D(rS_0-a)}$, and the susceptible density left behind the front is the root $S_1\in(0,S_0)$ of $a\ln(S_1/S_0)=r(S_1-S_0)$.

Let susceptible foxes $S$ (not moving) and rabid foxes $I$ (diffusing with coefficient $D>0$) satisfy $S_t=-rSI$, $I_t=DI_{xx}+rSI-aI$ on $\mathbb{R}$ with transmission $r>0$, death rate of rabid foxes $a>0$ and initial susceptible density $S_0>0$, and consider fronts $(S,I)(x-ct)$ with $S\to S_0$, $I\to 0$ ahead of the front and $S\to S_1\in(0,S_0)$, $I\to 0$ behind it.

**Theorem (Källén, Arcuri and Murray, 1985).** Under the hypotheses above, every such front satisfies $rS_0>a$ and

$$
c\ge 2\sqrt{D\,(rS_0-a)} ,
$$

and its post-epidemic density $S_1$ solves $a\ln(S_1/S_0)=r(S_1-S_0)$, obtained by integrating the infected equation over the line and using $rSI=c\,S'$ in the wave coordinate; fronts exist for every $c$ satisfying this bound.

## Depends on

None.

## Proof depends on

- [Asymptotic speed of propagation for the spatial Kermack–McKendrick epidemic](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/asymptotic-speed-of-propagation-for-the-spatial-kendall-type-epidemic.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Rabies model with immobile susceptibles and its travelling-wave reduction.
2. Necessity of the speed bound from the linearization ahead of the front.
3. Integral identities giving the post-epidemic density $S_1$ and existence of fronts.

## Sources

- [A. Källén, P. Arcuri and J. D. Murray, *A simple model for the spatial spread and control of rabies*, Journal of Theoretical Biology 116 (1985), 377-393](https://doi.org/10.1016/S0022-5193(85)80276-9)
