# Duality and extremal invariant measures of simple exclusion processes

The symmetric simple exclusion process is self-dual with finite-particle stirring and has only product Bernoulli extremal invariant measures $\nu_\rho$, while 1D ASEP ($p \ne q$) also admits countably many blocking measures.

Consider the simple exclusion process on $\mathbb{Z}$ with asymmetry parameters $p, q \ge 0$ ($p + q = 1$).

1. **SSEP self-duality and classification ($p = q = 1/2$):** for every initial $\eta \in \{0, 1\}^{\mathbb{Z}}$, finite $A \subset \mathbb{Z}$, and $t \ge 0$,

    $$
    \mathbb{P}^\eta\bigl(\eta_t(x) = 1 \text{ for all } x \in A\bigr) = \mathbb{P}^A\bigl(\eta(y) = 1 \text{ for all } y \in A_t\bigr),
    $$

    where $(A_t)$ is the finite SSEP of $|A|$ particles. By Liggett's classification on any graph where every bounded $p$-harmonic function is constant (for example, any irreducible recurrent graph or $\mathbb{Z}^d$), the extremal invariant measures of SSEP are precisely the i.i.d. product Bernoulli measures $\{\nu_\rho : \rho \in [0, 1]\}$ (more generally, they are indexed by $[0, 1]$-valued $p$-harmonic functions $\alpha$).

2. **1D ASEP extremal invariant measures ($p > q$):** the extremal invariant measures of 1D ASEP consist of the translation-invariant product Bernoulli measures $\{\nu_\rho : \rho \in [0, 1]\}$ together with the countable family of reversible **blocking measures** $\{\mu^{(n)} : n \in \mathbb{Z}\}$ supported on configurations with finite conserved charge

    $$
    H(\eta) = \sum_{x < 0} \eta(x) - \sum_{x \ge 0} \bigl(1 - \eta(x)\bigr) = n.
    $$

    When $q > 0$, if $\nu$ is the reversible product measure with marginals $\nu(\eta(x) = 1) = (1 + (q/p)^x)^{-1}$, then $\mu^{(n)} = \nu(\cdot \mid H = n)$; when $q = 0$ (TASEP), $\mu^{(n)}$ is the Dirac mass on the shifted step configuration $\mathbf{1}_{\{x \ge -n\}}$.

## Depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)
- [Harris graphical construction of interacting particle systems](harris-graphical-construction-of-ips.md)

## Proof depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)
- [Harris graphical construction of interacting particle systems](harris-graphical-construction-of-ips.md)

## Sources

- T. M. Liggett, *Interacting Particle Systems*, Classics in Mathematics, Springer (2005), [Springer](https://link.springer.com/book/10.1007/b138374), Chapter VIII, Theorem 1.1, Theorem 1.44, and Theorem 3.19 (pp. 364–399).
- T. M. Liggett, *Coupling the simple exclusion process*, Ann. Probab. 4 (1976), 339–356, [Project Euclid](https://doi.org/10.1214/aop/1176996084).
