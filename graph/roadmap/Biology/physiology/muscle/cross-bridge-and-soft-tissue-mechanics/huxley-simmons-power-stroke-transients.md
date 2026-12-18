# Huxley-Simmons theory of tension transients

Huxley and Simmons explained tension transients by an elastic element in series with a two-position power-stroke element: after a length step, tension first changes linearly, then quickly recovers to a sigmoidal curve set by Boltzmann equilibrium of the stroke.

Let $N$ identical attached cross-bridges act in parallel, each consisting of a linear spring of stiffness $K>0$ in series with an element that occupies position $1$ or position $2$, the latter stretching the spring by an extra $h>0$, with internal energies $V_1,V_2$. At isometric steady state the spring extension in position $1$ is $e_0$. After a step $y$ (positive for stretch), put $\Delta(y)=V_2-V_1+Kh(e_0+y+h/2)$ and $p(y)=\bigl(1+e^{\Delta(y)/(k_BT)}\bigr)^{-1}$, and assume transitions obey $k_+(y)/k_-(y)=e^{-\Delta(y)/(k_BT)}$.

**Theorem (Huxley and Simmons, 1971).** Under the hypotheses above, immediately after the step the tension is the linear function $T_1(y)=NK(e_0+y+h\,p(0))$, and after the quick equilibration of the two positions it is

$$
T_2(y)=NK\bigl(e_0+y+h\,p(y)\bigr),
$$

approached exponentially at rate $r(y)=k_+(y)+k_-(y)$. Since $p$ is decreasing in $y$, $T_2$ is flatter than $T_1$ near $y=0$, and when $k_-$ is independent of $y$ the rate $r$ increases for releases ($y<0$).

## Depends on

None.

## Proof depends on

- [Sliding-filament model of sarcomere shortening](../sliding-filament-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cross-bridge with a linear elastic element in series with a two-position power-stroke element
2. Boltzmann equilibrium between the two positions after a step length change
3. Instantaneous and early-recovered tension curves and the quick-recovery rate

## Sources

- [A. F. Huxley and R. M. Simmons, *Proposed mechanism of force generation in striated muscle*, Nature 233 (1971), 533-538](https://doi.org/10.1038/233533a0)
