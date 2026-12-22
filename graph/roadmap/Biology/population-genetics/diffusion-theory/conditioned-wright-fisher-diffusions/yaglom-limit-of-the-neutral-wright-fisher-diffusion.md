# Yaglom limit of the neutral Wright–Fisher diffusion

Let $K_t$ be the [neutral Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md) on $[0, 1]$, the transition kernel of the diffusion with generator $\frac12x(1 - x)\partial_x^2$ whose endpoints $0$ and $1$ are absorbing. Fix $x \in (0, 1)$. Then $K_t(x, (0, 1)) > 0$ for all sufficiently large $t$, and for those $t$ the conditional law of the position at time $t$ given that it lies in $(0, 1)$,

$$Q_{t, x}(A) = \frac{K_t(x, A)}{K_t(x, (0, 1))}, \qquad A \subseteq (0, 1) \text{ Borel},$$

converges weakly to the uniform law on $(0, 1)$ as $t \to \infty$: $\int f\,dQ_{t, x} \to \int_0^1 f(y)\,dy$ for every bounded continuous $f \colon (0, 1) \to \mathbb R$. The limit is the same for every interior starting point $x$. Starting points $x = 0$ and $x = 1$ are excluded: there $K_t(x, (0, 1)) = 0$ for every $t$, as the [identification page](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md) states, and $Q_{t, x}$ is undefined.

## Depends on

- [Transition kernel of the neutral Wright–Fisher diffusion](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md)

## Proof depends on

- [Survival asymptotics of the neutral Wright–Fisher diffusion](survival-asymptotics-of-the-neutral-wright-fisher-diffusion.md)
- [The neutral Gegenbauer series identifies the Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md)
- [Convergence and PDEs of the neutral Gegenbauer series](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-1955-eigen-series-convergence-and-pde-for.md)

## Expansion

1. The survival asymptotics give $K_t(x, (0, 1)) > 0$ for large $t$, because $6x(1 - x) > 0$.
2. For $t > 0$ the identification page gives $Q_{t, x}(A) = \int_A q_t(y)\,dy$ with $q_t(y) = p_t(x, y)/\int_0^1 p_t(x, z)\,dz$.
3. The series page gives $p_t(x, y) = x(1 - x)\bigl(6e^{-t} + O(e^{-3t})\bigr)$ uniformly in $y$, so $q_t(y) \to 1$ uniformly in $y$; this gives convergence of $Q_{t, x}$ to the uniform law in total variation, hence weakly.

## Sources

- T. E. Huillet, A branching diffusion model of selection: from the neutral Wright–Fisher case to the one including mutations, arXiv:1107.2504v1 (2011): Section 2.3, equation (8) (the conditional law given no absorption by time $t$ has a limit that does not depend on the starting point, the Yaglom limit), and Section 4.1, equation (21) and the sentence after it (for the neutral diffusion the leading term of the transition density does not depend on $y$, so the conditional law given no absorption by time $t$ converges in distribution to the uniform law). The arXiv listing states the paper is to appear in International Mathematical Forum (arXiv:1107.2504v1, listing read 2026-12-19). <https://arxiv.org/abs/1107.2504v1>
- R. C. Griffiths, P. A. Jenkins and D. Spanò, Wright–Fisher diffusion bridges, Theor. Popul. Biol. 122 (2018), 67–77 (not read; unverified); arXiv:1703.00208v3, Section 2.1 (the Yaglom density, the limit density given no fixation in $(0, t)$, is proportional to the first orthogonal polynomial times the speed density, which for $\theta_1 = \theta_2 = 0$ is the constant $1$ on $(0, 1)$). <https://doi.org/10.1016/j.tpb.2017.09.005> <https://arxiv.org/abs/1703.00208v3>
