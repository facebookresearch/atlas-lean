# Double ramification cycles and the Janda–Pandharipande–Pixton–Zvonkine formula

For any vector $A = (a_1, \dots, a_n) \in \mathbb{Z}^n$ with $\sum_{i=1}^n a_i = 0$ and $2g - 2 + n > 0$, the double ramification cycle $\mathrm{DR}_g(A) \in H^{2g}(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ is tautological and equals the constant term in $r$ of Pixton's polynomial weighting sum over stable graphs.

For $A \ne 0$, the restriction of $\mathrm{DR}_g(A)$ to the open locus $\mathcal{M}_{g,n}$ is the codimension-$g$ cycle of marked curves $(C; p_1, \dots, p_n)$ satisfying $\mathcal{O}_C(\sum_{i=1}^n a_i p_i) \cong \mathcal{O}_C$ (whereas for $A = 0$ the condition holds on all of $\mathcal{M}_{g,n}$ and $\mathrm{DR}_g(0, \dots, 0) = (-1)^g \lambda_g$ via the obstruction bundle $\mathbb{E}^\vee$). Globally on $\overline{\mathcal{M}}_{g,n}$ for every $A$ with $\sum a_i = 0$, $\mathrm{DR}_g(A)$ is defined as the pushforward of the virtual fundamental class of the moduli space of rubber maps to $\mathbb{P}^1$ relative to $0$ and $\infty$ with ramification profile $A$. For each integer $r \ge 1$, let $P_g^{g, r}(A) \in R^g(\overline{\mathcal{M}}_{g,n})$ be Pixton's codimension-$g$ class summed over $\Gamma \in G_{g,n}$ and mod-$r$ weightings $w$ balancing $A$ at every vertex. The Janda–Pandharipande–Pixton–Zvonkine theorem proves:

1. for $r$ sufficiently large, $P_g^{g, r}(A)$ is a polynomial in $r$ with coefficients in $R^g(\overline{\mathcal{M}}_{g,n})$;
2. its constant term at $r = 0$ equals the double ramification cycle:

$$\mathrm{DR}_g(A) = 2^{-g} P_g^{g, 0}(A) \in R^g(\overline{\mathcal{M}}_{g,n}) \subseteq H^{2g}(\overline{\mathcal{M}}_{g,n}, \mathbb{Q}).$$

In particular, $\mathrm{DR}_g(0, \dots, 0) = (-1)^g \lambda_g$, and $\mathrm{DR}_g(A)$ is a polynomial of degree $2g$ in $(a_1, \dots, a_n)$.

## Depends on

- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](decorated-strata-additive-generators.md)
- [Weighted Graph Class](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-chow-operators/weighted-graph-class.md)
- [Polynomiality of Pixton's weighting sums](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-polynomiality.md)

## Proof depends on

- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](decorated-strata-additive-generators.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [Weighted Graph Class](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-chow-operators/weighted-graph-class.md)
- [Polynomiality of Pixton's weighting sums](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-polynomiality.md)

## Expansion

This frontier theorem is still to be expanded into modular steps:

- definition of the moduli space of rubber stable maps to $\mathbb{P}^1$ relative to $0, \infty$ and its virtual fundamental class defining $\mathrm{DR}_g(A)$ (Janda–Pandharipande–Pixton–Zvonkine 2017, §0.2);
- polynomiality of Pixton's mod-$r$ graph weighting sums $P_g^{d,r}(A)$ via Ehrhart-type lattice counting (recorded in the polynomiality node for $S(r)$);
- localization on the space of stable maps to $\mathbb{P}^1[r]$ (the $r$-th root stack at $\infty$) comparing $\mathrm{DR}_g(A)$ to the $r = 0$ constant term of Pixton's class (Janda–Pandharipande–Pixton–Zvonkine 2017, Theorem 1).

## Sources

- F. Janda, R. Pandharipande, A. Pixton, and D. Zvonkine, *Double ramification cycles on the moduli spaces of curves*, Publ. Math. IHÉS 125 (2017), Theorem 1, pp. 221–266, [https://doi.org/10.1007/s10240-017-0088-x](https://doi.org/10.1007/s10240-017-0088-x).
- R. Hain, *Normal functions and the geometry of moduli spaces of curves*, in *Handbook of Moduli, Vol. I*, ALM 24, International Press, 2013, §11, pp. 527–578.
