# Harsanyi's purification theorem

A player in a mixed strategy equilibrium is indifferent among the pure strategies being mixed, so it is unclear why the player should randomize with exactly the equilibrium probabilities. Harsanyi (1973) answered that payoffs are always subject to small private disturbances: in the disturbed game almost every type of every player has a unique best reply and plays a pure strategy, and as the disturbances vanish the resulting distribution of pure strategies converges to the mixed equilibrium of the undisturbed game.

## Statement

Let $G$ be a finite game in strategic form with nonempty finite pure strategy sets $S_i$ and payoffs $G_i$. For $\varepsilon\gt 0$ let $G^{\varepsilon}$ be the disturbed game in which each player $i$ privately observes a random vector $\theta_i\in\mathbb{R}^S$ and receives payoff $G_i(s)+\varepsilon\theta_i(s)$, where $\theta_1,\dots,\theta_n$ are independent and each has an absolutely continuous distribution with bounded support and a continuously differentiable density.

1. **Essential purity.** For every $\varepsilon\gt 0$, in every Bayesian equilibrium of $G^{\varepsilon}$, almost every observation $\theta_i$ of every player $i$ has a unique best reply, which is a pure strategy of $G$. Thus every equilibrium of $G^{\varepsilon}$ is, up to a null set of observations, an equilibrium in pure strategies $b_i\colon\mathbb{R}^S\to S_i$.
2. **Purification of regular equilibria.** Let $\sigma$ be a regular Nash equilibrium of $G$. Then there is $\bar\varepsilon\gt 0$ such that for every $\varepsilon\in(0,\bar\varepsilon)$ the disturbed game $G^{\varepsilon}$ has a pure strategy equilibrium $b^{\varepsilon}=(b^{\varepsilon}_1,\dots,b^{\varepsilon}_n)$ with the property that, for every player $i$ and every $s_i\in S_i$,

    $$
    \lim_{\varepsilon\to 0}\Pr\big(b^{\varepsilon}_i(\theta_i)=s_i\big)=\sigma_i(s_i).
    $$

## Depends on

- [Extensive-form assessments and perturbations](extensive-form-assessments-and-perturbations.md)
- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)

## Proof depends on

- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)
- [Extensive-form assessments and perturbations](extensive-form-assessments-and-perturbations.md)

## Expansion

- Essential purity: for fixed strategies of the others, the set of observations at which two pure strategies of player $i$ give equal disturbed payoffs is contained in a hyperplane of $\mathbb{R}^S$, which is null for an absolutely continuous distribution.
- Reduce an equilibrium of $G^{\varepsilon}$ to the vector of induced choice probabilities, and write the equilibrium condition as a fixed point equation in $\Sigma$ depending smoothly on $\varepsilon$, using the continuously differentiable densities.
- At $\varepsilon=0$ the equation is solved by $\sigma$; regularity makes the relevant Jacobian nonsingular, and the implicit function theorem gives a continuous branch of solutions for small $\varepsilon$.

## Sources

- John C. Harsanyi, "Games with randomly disturbed payoffs: A new rationale for mixed-strategy equilibrium points", *International Journal of Game Theory* 2(1):1–23, 1973, [doi:10.1007/bf01737554](https://doi.org/10.1007/bf01737554).
