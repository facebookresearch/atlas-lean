# Feller semigroup and transition kernels of the Wright–Fisher diffusion with selection

Let $\alpha \in \mathbb{R}$, with no mutation ($\theta = 0$), and let $P^\alpha_x$ be the law of the Wright–Fisher diffusion with genic selection $\alpha$ started at $x$, obtained from the neutral law $P^0_x$ by the change of measure with density process $Z^\alpha$ of [the uniqueness for the selection martingale problem](../../wright-fisher-diffusion-with-selection-and-mutat/uniqueness-for-the-selection-martingale-problem.md). Let $\kappa^\alpha_t(x, \cdot)$ be the law of $X_t$ under $P^\alpha_x$. Then:

1. $(\kappa^\alpha_t)_{t \ge 0}$ is a family of Markov kernels satisfying the Chapman–Kolmogorov equations;
2. the semigroup $P^\alpha_t f(x) = \mathbb{E}^0_x\bigl[Z^\alpha_t\, f(X_t)\bigr]$ has the Feller property: $x \mapsto P^\alpha_t f(x)$ is continuous for $f \in C[0, 1]$;
3. the canonical process under $P^\alpha_x$ is Markov with transition kernels $\kappa^\alpha$.

## Depends on

- [Uniqueness for the selection martingale problem by an inverse change of measure](../../wright-fisher-diffusion-with-selection-and-mutat/uniqueness-for-the-selection-martingale-problem.md)

## Proof depends on

- [Strong Markov property of the neutral Wright–Fisher diffusion](../strong-markov-property-of-the-wright-fisher-diff/cond-exp-stopped-value-add-ae-eq.md)
- [Whole-path strong Markov property of the neutral realization](../strong-markov-property-of-the-wright-fisher-diff/cond-exp-modified-state-path-stopped-val.md)
- [The neutral Wright–Fisher kernels form a Feller family](is-feller-family-neutral-kernel.md)
- [Strong continuity of the Wright–Fisher diffusion semigroup](../wright-fisher-semigroup-and-moment-duality/tendsto-wf-semigroup-nhds-ge-zero.md)
- [The Feller domain of the neutral Wright–Fisher generator](../wright-fisher-semigroup-and-moment-duality/explicit-feller-domain-of-the-neutral-wf-generat.md)
- [Selection density on neutral path space without stochastic integrals](../construction-of-the-neutral-wright-fisher-diffus/selection-density-on-neutral-path-space-no-stoch.md)
- [Selection path measure by exponential change of measure](../construction-of-the-neutral-wright-fisher-diffus/selection-path-measure-by-exponential-change-of.md)
- [Pushforward of a kernel](../../../../../Probability/kernels/pushforward-of-a-kernel/transporting-the-output-measure.md)
- [Markov property under a compensated $h$-transform](markov-property-under-a-compensated-h-transform.md)
- [Kernel form of the Markov property](map-restrict-eq-comp.md)
- [Modified process has the canonical coordinate laws](../construction-of-the-neutral-wright-fisher-diffus/map-restrict-modified-eq-coordinate.md)
- [One-time marginals of the raw Wright–Fisher path measure](../construction-of-the-neutral-wright-fisher-diffus/map-eval-raw-measure.md)

## Expansion

1. The Feller continuity of $x \mapsto P^\alpha_t f(x)$, from the continuity in $x$ of the neutral path law.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 4, Theorem 4.2 (a well-posed martingale problem gives a Markov process).
- K. Fleischmann and J. M. Swart, [*Trimmed trees and embedded particle systems*](https://doi.org/10.1214/009117904000000090), *The Annals of Probability* 32 (2004), 2179–2221, §2.3.3, proof of Lemma 3, (2.49)–(2.51), p. 28 of the electronic reprint (arXiv:math/0410113v1), for the Markov property under a compensated $h$-transform.
