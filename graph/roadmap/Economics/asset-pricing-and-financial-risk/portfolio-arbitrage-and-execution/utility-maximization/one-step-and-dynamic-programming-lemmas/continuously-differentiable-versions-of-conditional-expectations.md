# Continuously differentiable versions of conditional expectations

Let $C(z, \omega)$, $z \in [0, 1]^2$, be continuously differentiable in $z$ for almost every $\omega$ and measurable in $\omega$ for each $z$, with $E \sup_z |C(z)| < \infty$ and $E[\sup_z |\partial_1 C(z)| + \sup_z |\partial_2 C(z)|] < \infty$. Then $z \mapsto E(C(z) \mid \mathcal H)$ has a version that is almost surely continuously differentiable.

## Depends on

- [The one-step utility maximization setting](one-step-utility-maximization-setting.md)

## Proof depends on

- [The one-step utility maximization setting](one-step-utility-maximization-setting.md)
- [Measurability of a random field in the continuously differentiable norm](measurability-of-a-random-field-in-the-continuously-differentiable-norm.md)

## Expansion


The proof first regards the field as a Borel-measurable random element of $C^1([0,1]^2)$ with integrable norm. The remaining ingredient is the Banach-valued conditional expectation result invoked in the proof of Lemma A.3 as Proposition V-2-5 of Neveu’s *Discrete Parameter Martingales*.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Appendix, Lemma A.3 and its proof.
