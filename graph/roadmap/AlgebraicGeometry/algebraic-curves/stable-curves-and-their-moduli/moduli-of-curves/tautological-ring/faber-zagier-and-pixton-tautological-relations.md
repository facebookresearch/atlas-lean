# Faber–Zagier and Pandharipande–Pixton–Zvonkine tautological relations

Pixton's generalized Faber–Zagier relations hold in the tautological ring $R^*(\overline{\mathcal{M}}_{g,n})$ (both in cohomology and in Chow) for all $g, n \ge 0$ with $2g - 2 + n > 0$, providing an explicit family of relations among decorated boundary strata conjectured to be complete.

Let $g, n \ge 0$ with $2g - 2 + n > 0$, and let $A = (a_1, \dots, a_n) \in \{0, 1\}^n$. Pixton defines explicit tautological classes $P_g^{d, A} \in R^d(\overline{\mathcal{M}}_{g,n})$ as sums over decorated stable graphs $\Gamma \in G_{g,n}$ weighted by the coefficients of hypergeometric $R$-matrix power series $A(T), B(T)$ and $\{0, 1, 2\}$-weightings on the half-edges arising from Witten's $3$-spin theory. Then:

1. **Cohomological PPZ theorem** (Pandharipande–Pixton–Zvonkine 2015): $P_g^{d, A} = 0$ in $RH^d(\overline{\mathcal{M}}_{g,n})$ for every codimension $d$ satisfying $3d > g - 1 + \sum_{i=1}^n a_i$;
2. **Chow-theoretic extension** (Janda 2017): the same relations $P_g^{d, A} = 0$ hold in the Chow tautological ring $R^d(\overline{\mathcal{M}}_{g,n}) \subseteq A^d(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$;
3. **Restriction to $\mathcal{M}_g$**: restricting to the open locus $\mathcal{M}_g$ recovers the original Faber–Zagier relations in $R^*(\mathcal{M}_g)$, which Pandharipande–Pixton proved in Chow via stable quotients on $\mathbb{P}^1$.

## Depends on

- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](decorated-strata-additive-generators.md)
- [Weighted Graph Class](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-chow-operators/weighted-graph-class.md)

## Proof depends on

- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](decorated-strata-additive-generators.md)
- [Faber's conjectures and intersection-number formula for $R^*(\mathcal{M}_g)$](faber-gorenstein-and-proportionality-conjectures.md)
- [Weighted Graph Class](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-chow-operators/weighted-graph-class.md)

## Expansion

This frontier umbrella theorem is still to be expanded into modular steps:

- construction of Witten's $3$-spin CohFT on $\overline{\mathcal{M}}_{g,n}$ and its virtual degree bound in codimension $d > (g - 1 + \sum a_i)/3$ (Pandharipande–Pixton–Zvonkine 2015, §2);
- computation of the Givental $R$-matrix of the $A_2$ Frobenius manifold via Airy / Bessel asymptotic series and extraction of the shifted hypergeometric series $A(T), B(T)$ (Pandharipande–Pixton–Zvonkine 2015, §3);
- Teleman reconstruction of the $3$-spin CohFT identifying its vanishing high-codimension components with Pixton's graph sums (Pandharipande–Pixton–Zvonkine 2015, Theorem 0.2);
- Janda's equivariant Chow lift via stable maps to $\mathbb{P}^1$ and $\mathbb{Z}/3$-quotients proving the relations in $A^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ (Janda 2017, Theorem 1).

## Sources

- R. Pandharipande, A. Pixton, and D. Zvonkine, *Relations on $\overline{\mathcal{M}}_{g,n}$ via $3$-spin structures*, J. Amer. Math. Soc. 28 (2015), Theorem 0.2 and Theorem 3, pp. 279–309, [https://doi.org/10.1090/S0894-0347-2014-00808-0](https://doi.org/10.1090/S0894-0347-2014-00808-0).
- F. Janda, *Relations on $\overline{\mathcal{M}}_{g,n}$ via equivariant Gromov–Witten theory of $\mathbb{P}^1$*, Algebr. Geom. 4 (2017), Theorem 1, pp. 311–336, [https://doi.org/10.14231/AG-2017-018](https://doi.org/10.14231/AG-2017-018).
- R. Pandharipande and A. Pixton, *Relations in the tautological ring of the moduli space of curves*, Pure Appl. Math. Q. 17 (2021), no. 2, Theorem 1, pp. 717–771, [https://doi.org/10.4310/pamq.2021.v17.n2.a7](https://doi.org/10.4310/pamq.2021.v17.n2.a7).
