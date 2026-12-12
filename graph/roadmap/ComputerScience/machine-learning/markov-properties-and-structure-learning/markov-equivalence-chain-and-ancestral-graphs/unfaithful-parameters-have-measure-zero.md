# Meek strong completeness: unfaithful parameters form a measure-zero set

For a fixed DAG, the parameters whose joint law has an independence not read off by d-separation form a Lebesgue-null set, so almost every law Markov to the DAG is faithful to it.

**Theorem (strong completeness of d-separation).** Let $G$ be a DAG on a finite vertex set $V$ with finite value sets $\mathcal X_v$ with $|\mathcal X_v|\ge2$. Parametrize the laws that factorize according to $G$ by their conditional probability tables $\theta=(\theta_{v\mid \mathrm{pa}(v)})$, a point of a product of open simplices $\Theta_G$ with Lebesgue measure. The set

$$
\Theta_G^{\mathrm{unf}}=\{\theta\in\Theta_G:\ X_A\perp\!\!\!\perp X_B\mid X_C\text{ under }P_\theta\text{ for some disjoint }A,B,C\text{ with }A,B\text{ not d-separated by }C\text{ in }G\}
$$

has Lebesgue measure zero. The same holds for linear structural equation models with Gaussian errors, parametrized by edge coefficients and positive error variances.

## Expansion

For each triple $(A,B,C)$ not d-separated, conditional independence is a system of polynomial equations in $\theta$; the existence of one law Markov to $G$ violating it (weak completeness) shows the polynomial is not identically zero, and the zero set of a nonzero polynomial is Lebesgue-null. A finite union over triples stays null. A good expansion adds pages for the polynomial parametrization of discrete and Gaussian DAG models and the measure-zero property of proper algebraic subsets.

## Depends on

- [Completeness of d-separation](../../probabilistic-graphical-models/bayesian-networks/exists-not-cond-indep-of-not-d-separated.md)
- [Faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/faithful.md)
- [The global Markov property](../../probabilistic-graphical-models/bayesian-networks/cond-indep-of-d-separated.md)

## Proof depends on

- [Completeness of d-separation](../../probabilistic-graphical-models/bayesian-networks/exists-not-cond-indep-of-not-d-separated.md)
- [Faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/faithful.md)
- [The global Markov property](../../probabilistic-graphical-models/bayesian-networks/cond-indep-of-d-separated.md)

## Sources

- C. Meek, *Strong completeness and faithfulness in Bayesian networks*, Proceedings of UAI 1995, 1995 (arXiv:1302.4973v1). Theorems 7-8 (Section 4). <https://arxiv.org/abs/1302.4973v1>
- P. Spirtes, C. Glymour, R. Scheines, *Causation, Prediction, and Search (2nd ed.)*, MIT Press, 2000. Theorem 3.2 (Section 3.5). <https://doi.org/10.7551/mitpress/1754.001.0001>
