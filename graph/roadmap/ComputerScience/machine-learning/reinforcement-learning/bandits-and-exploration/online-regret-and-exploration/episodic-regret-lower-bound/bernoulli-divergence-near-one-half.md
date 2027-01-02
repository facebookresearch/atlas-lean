# Bernoulli divergence near one half

For every $\varepsilon \in [0, 1/4]$, the [binary relative entropy](../../../../../../InformationTheory/information-inequalities/binary-relative-entropy/binary-relative-entropy.md) satisfies

$$\mathrm{kl}\bigl(\tfrac12 \,\big\|\, \tfrac12 + \varepsilon\bigr) \le 4 \varepsilon^2 .$$

## Depends on

- [Binary relative entropy](../../../../../../InformationTheory/information-inequalities/binary-relative-entropy/binary-relative-entropy.md)

## Proof depends on

None.

## Proof outline

With the natural logarithm, $\mathrm{kl}(\frac12 \,\|\, \frac12 + \varepsilon) = -\frac12 \log(1 - 4\varepsilon^2)$, and
$-\log(1 - x) \le \frac{1}{1 - x} - 1$ for $0 < x < 1$ gives the bound $\frac{2\varepsilon^2}{1 - 4\varepsilon^2}$; for
$\varepsilon \le 1/4$, $1 - 4\varepsilon^2 \ge 3/4 > 1/2$.

## Sources

- O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, "Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds Revisited", *Proceedings of the 32nd International Conference on Algorithmic Learning Theory* (ALT 2021), PMLR 132, [PDF](https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf), Lemma 14 in Appendix E, with its proof (p. 21 of the PMLR PDF).
