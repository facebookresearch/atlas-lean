# Logistic equation with a constant removal rate

Let $M>0$ be the carrying capacity without removal and let $k>0$. A scalar logistic model with constant harvesting at rate $h\ge0$ is the autonomous differential equation

$$x'(t)=kx(t)\bigl(M-x(t)\bigr)-h.$$

The quantity subtracted per unit time is $h$, independent of the current state. An equilibrium is a constant state $x(t)=s$ for which $ks(M-s)-h=0$.

## Depends on

- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivative is with respect to real time.

## Related topics

- [Harvested logistic trajectory](../../../../../../Biology/population-dynamics/single-species-growth-and-delays/logistic-growth-equation/harvest-traj.md): the removal term there is proportional to the state, not constant.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §1.6, pp. 51–52 (autonomous equations, equilibria and logistic growth) and p. 53 (constant harvesting and its equilibrium equation).
