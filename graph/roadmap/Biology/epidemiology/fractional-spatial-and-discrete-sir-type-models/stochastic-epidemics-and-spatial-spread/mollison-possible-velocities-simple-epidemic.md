# Mollison's possible velocities for a simple stochastic epidemic

For the simple epidemic on the line in which infectives remain infectious and generate new infections at displacements drawn from $V$, the furthest infective advances at speed $c=\inf_{\theta>0}\alpha M_V(\theta)/\theta$ when $V$ has an exponential moment, and faster than linearly otherwise.

Let individuals form a branching structure on $\mathbb{R}$: each infective, which never recovers, produces new infectives at the points of a Poisson process of rate $\alpha>0$, each placed at the infective's position plus an independent displacement with symmetric distribution $V\neq\delta_0$, with moment generating function $M_V(\theta)=\int e^{\theta x}V(dx)\in[1,\infty]$; this is the simple epidemic without depletion of susceptibles, which bounds the epidemic with depletion. Let $X_t$ be the position of the furthest infective at time $t$, starting from one infective at $0$.

**Theorem (Mollison, 1972).** Under the hypotheses above, if $M_V(\theta)<\infty$ for some $\theta>0$, then $X_t/t\to c$ almost surely on survival, where

$$
c=\inf_{\theta>0}\frac{\alpha\,M_V(\theta)}{\theta}\in(0,\infty),
$$

while if $M_V(\theta)=\infty$ for every $\theta>0$ then $X_t/t\to\infty$. The statement concerns the branching model, which bounds from above the spread of the epidemic with depletion of susceptibles.

## Depends on

None.

## Proof depends on

- [Kingman's subadditive ergodic theorem](../../../../Dynamics/ergodic-theory/kingman-s-subadditive-ergodic-theorem/kingman-ae-general.md)
- [Asymptotic speed of propagation for the spatial Kermack–McKendrick epidemic](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/asymptotic-speed-of-propagation-for-the-spatial-kendall-type-epidemic.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Spatial simple epidemic and its embedded branching random walk.
2. Laplace transform of the contact distribution and the speed formula.
3. Subadditive ergodic argument for the stochastic speed and acceleration for heavy tails.

## Sources

- [D. Mollison, *Possible velocities for a simple epidemic*, Advances in Applied Probability 4 (1972), 233-257](https://doi.org/10.2307/1425997)
