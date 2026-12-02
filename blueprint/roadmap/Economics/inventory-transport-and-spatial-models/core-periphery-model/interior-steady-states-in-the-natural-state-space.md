# Interior steady states in the natural state space

In [Krugman's core–periphery model](krugman-core-periphery-model.md), with the natural parameters $\phi, x, \theta$ and the unique solution $(Y(\eta), \Delta(\eta), q(\eta))$ of the natural system (26) from [the natural state space](natural-state-space.md), let

$$\mathcal N_0 = \{\eta > 0 : q(\eta) = 1\},$$

and let $M$ be the [mobile-expenditure ratio](mobile-expenditure-ratio-is-increasing.md).

**Theorem.**

1. For every $\lambda \in (0, 1)$, $v_1 - v_2$ at the instantaneous equilibrium has the sign of $\ln q(M(\lambda))$.
2. $M$ maps the set $\mathcal L_0 \cap (0, 1)$ of interior steady states bijectively onto $\mathcal N_0$. In particular the two sets have the same number of elements, and $1/2 \in \mathcal L_0$ corresponds to $1 \in \mathcal N_0$.

**Proof.** (1) For $\lambda \in (0, 1)$, the natural variables at $\lambda$ solve the natural system at $M(\lambda)$, so $(v_1/v_2)^\sigma = q(M(\lambda))$ by uniqueness, and $\sigma > 0$. (2) By the instantaneous-equilibrium page, $\lambda \in (0, 1)$ belongs to $\mathcal L_0$ exactly when $v_1 = v_2$ at the instantaneous equilibrium. By (1) that holds exactly when $M(\lambda) \in \mathcal N_0$. $M$ is a bijection of $(0, 1)$ onto $(0, \infty)$. Finally $M(1/2) = 1$ and $q(1) = 1$.

## Depends on

- [The natural state space of the core–periphery model](natural-state-space.md)
- [The mobile-expenditure ratio is an increasing bijection](mobile-expenditure-ratio-is-increasing.md)

## Proof depends on

- [Existence, uniqueness and continuity of the instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md)
- [The natural state space of the core–periphery model](natural-state-space.md)
- [The mobile-expenditure ratio is an increasing bijection](mobile-expenditure-ratio-is-increasing.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.6, (27)–(28) and Proposition 1, pp. 215–216 ("Let $M_0\colon \mathcal L_0 \to \mathcal N_0$ ... Then $M_0$ is a bijection, implying $\#\mathcal L_0 = \#\mathcal N_0$"). The published page defines $\mathcal L_0$ over $[0, 1]$ and $\mathcal N_0$ over $\eta \ge 0$. This page states the bijection for interior steady states, $\lambda \in (0, 1)$ and $\eta \in (0, \infty)$, because $\lambda = 1$ has no finite image under $M$. Part 1 is stated here for use in stability statements. Read in the published version.
