# Bernoulli divergence near one half

For $p, q \in [0, 1]$ let $\mathrm{kl}(p, q) = p \log \frac pq + (1 - p) \log \frac{1 - p}{1 - q}$ be the
Kullback–Leibler divergence between the Bernoulli distributions with means $p$ and $q$ (natural logarithm). Then for
every $\varepsilon \in [0, 1/4]$,

$$\mathrm{kl}\bigl(\tfrac12, \tfrac12 + \varepsilon\bigr) \le 4 \varepsilon^2 .$$

Indeed $\mathrm{kl}(\frac12, \frac12 + \varepsilon) = -\frac12 \log(1 - 4\varepsilon^2) \le \frac{2\varepsilon^2}{1 - 4\varepsilon^2}$, and
$1 - 4\varepsilon^2 \ge 3/4 > 1/2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, "Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds Revisited", *Proceedings of the 32nd International Conference on Algorithmic Learning Theory* (ALT 2021), PMLR 132, [PDF](https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf), Lemma 14 in Appendix E, with its proof (p. 21 of the PMLR PDF).
