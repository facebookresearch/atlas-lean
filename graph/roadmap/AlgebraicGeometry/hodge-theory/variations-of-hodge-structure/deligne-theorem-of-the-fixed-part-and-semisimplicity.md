# Deligne's theorem of the fixed part and semisimplicity of monodromy

For a polarized variation of rational Hodge structure over a smooth quasi-projective complex variety $S$, the space of global flat sections carries a constant pure polarized Hodge structure, and the monodromy representation of $\pi_1(S, s_0)$ is completely reducible.

Let $S$ be a smooth connected quasi-projective complex algebraic variety (or Zariski open subset of a compact Kähler manifold with simple normal crossing complement), and let $(\mathbb{V}_{\mathbb{Q}}, \mathcal{F}^\bullet, Q)$ be a polarized variation of rational Hodge structure of weight $k$ on $S$. Fix a base point $s_0 \in S$.

1. **Theorem of the fixed part.** For every global flat section $v \in H^0(S, \mathbb{V}_{\mathbb{Q}}) = (\mathbb{V}_{\mathbb{Q}, s_0})^{\pi_1(S, s_0)}$, the $(p,q)$-components $v_s^{p,q}$ of $v_s$ in $\mathbb{V}_{\mathbb{C}, s} = \bigoplus_{p+q=k} \mathcal{H}^{p,q}_s$ are flat sections of $\mathbb{V}_{\mathbb{C}}$. Consequently, $H^0(S, \mathbb{V}_{\mathbb{Q}})$ inherits a constant pure polarized rational Hodge structure of weight $k$, independent of $s_0$, making the inclusion $H^0(S, \mathbb{V}_{\mathbb{Q}})_S \hookrightarrow \mathbb{V}_{\mathbb{Q}}$ a morphism of polarized VHS.
2. **Rigidity.** Two polarized variations of $\mathbb{Z}$-Hodge structure over $S$ with isomorphic underlying local systems whose Hodge structures agree at a single point $s_0 \in S$ are globally isomorphic (applying the fixed-part theorem to $\underline{\operatorname{Hom}}(\mathbb{V}, \mathbb{V}')$).
3. **Semisimplicity.** The category of polarized variations of $\mathbb{Q}$-Hodge structure on $S$ is semisimple, and the monodromy representation $\rho : \pi_1(S, s_0) \to \operatorname{GL}(\mathbb{V}_{\mathbb{Q}, s_0})$ is completely reducible (its Zariski closure in $\operatorname{GL}(\mathbb{V}_{\mathbb{Q}, s_0})$ is a reductive algebraic group).

## Expansion

A full expansion should break this umbrella theorem into the following sub-results:

- Curvature negativity of the Hodge metric on $\mathcal{F}^{p_{\max}}$ and plurisubharmonicity of $\log\|v\|_h^2$ for flat sections $v$ (Griffiths's curvature formula, Griffiths 1970).
- Norm boundedness of flat sections near a normal crossing boundary divisor (via Schmid's nilpotent orbit theorem or Deligne's mixed Hodge structure on $H^0(S, \mathbb{V}_{\mathbb{Q}})$ for geometric VHS).
- Reduction of complete reducibility of $\mathbb{V}_{\mathbb{Q}}$ to the fixed-part theorem on $\underline{\operatorname{End}}(\mathbb{V}_{\mathbb{Q}})$ and on exterior powers $\bigwedge^r \mathbb{V}_{\mathbb{Q}}$ (Deligne 1971, §4.2, Theorem 4.2.6; Schmid 1973, Theorem 7.22).

## Depends on

- [Polarized variation of Hodge structure](variation-of-hodge-structure.md)
- [Period map and Griffiths infinitesimal period relation](period-map-and-infinitesimal-period-relation.md)
- [Polarized Hodge structures](../kahler-hodge-theory/polarized-hodge-structures.md)

## Proof depends on

- [Polarized variation of Hodge structure](variation-of-hodge-structure.md)
- [Period map and Griffiths infinitesimal period relation](period-map-and-infinitesimal-period-relation.md)
- [Polarized Hodge structures](../kahler-hodge-theory/polarized-hodge-structures.md)

## Sources

- P. Deligne, *Théorie de Hodge, II*, [Publ. Math. IHÉS 40 (1971), 5–57](https://doi.org/10.1007/BF02684692), §4.1–§4.2, Theorem 4.1.2 and Theorem 4.2.6.
- W. Schmid, *Variation of Hodge structure: the singularities of the period mapping*, [Invent. Math. 22 (1973), 211–319](https://doi.org/10.1007/BF01389674), §7, Theorem 7.22 and Corollary 7.23.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §10.2, Theorem 10.13 and Corollary 10.14.
