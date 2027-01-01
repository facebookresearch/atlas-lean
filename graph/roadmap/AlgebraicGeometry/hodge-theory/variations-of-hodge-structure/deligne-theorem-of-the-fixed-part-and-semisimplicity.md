# Deligne's theorem of the fixed part and semisimplicity of monodromy

For a polarized variation of rational Hodge structure over a smooth quasi-projective complex variety $S$, the space of global flat sections carries a constant pure polarized Hodge structure, and the monodromy representation of $\pi_1(S, s_0)$ is completely reducible.

Let $S$ be a smooth connected quasi-projective complex algebraic variety (or Zariski open subset of a compact Kähler manifold with simple normal crossing complement), and let $(\mathbb{V}_{\mathbb{Q}}, \mathcal{F}^\bullet, Q)$ be a polarized variation of rational Hodge structure of weight $k$ on $S$. Fix a base point $s_0 \in S$.

1. **Theorem of the fixed part.** For every global flat section $v \in H^0(S, \mathbb{V}_{\mathbb{Q}}) = (\mathbb{V}_{\mathbb{Q}, s_0})^{\pi_1(S, s_0)}$, the $(p,q)$-components $v_s^{p,q}$ of $v_s$ in $\mathbb{V}_{\mathbb{C}, s} = \bigoplus_{p+q=k} \mathcal{H}^{p,q}_s$ are flat sections of $\mathbb{V}_{\mathbb{C}}$. Consequently, $H^0(S, \mathbb{V}_{\mathbb{Q}})$ inherits a constant pure polarized rational Hodge structure of weight $k$, independent of $s_0$, making the inclusion $H^0(S, \mathbb{V}_{\mathbb{Q}})_S \hookrightarrow \mathbb{V}_{\mathbb{Q}}$ a morphism of polarized VHS.
2. **Rigidity.** Two polarized variations of $\mathbb{Z}$-Hodge structure over $S$ with isomorphic underlying local systems whose Hodge structures agree at a single point $s_0 \in S$ are globally isomorphic (applying the fixed-part theorem to $\underline{\operatorname{Hom}}(\mathbb{V}, \mathbb{V}')$).
3. **Semisimplicity.** The category of polarized variations of $\mathbb{Q}$-Hodge structure on $S$ is semisimple, and the monodromy representation $\rho : \pi_1(S, s_0) \to \operatorname{GL}(\mathbb{V}_{\mathbb{Q}, s_0})$ is completely reducible (its Zariski closure in $\operatorname{GL}(\mathbb{V}_{\mathbb{Q}, s_0})$ is a reductive algebraic group).

## Expansion

A full expansion should break this umbrella theorem into the following sub-results:

- Griffiths semipositivity (with the usual Chern curvature sign) of the Hodge metric on $\mathcal{F}^{p_{\max}}$ and plurisubharmonicity of $\log\|v\|_h^2$ for flat sections $v$ (Griffiths's curvature formula, Griffiths 1970).
- Norm boundedness of single-valued invariant flat sections near a normal crossing boundary divisor (via Schmid's nilpotent orbit theorem or Deligne's mixed Hodge structure on $H^0(S, \mathbb{V}_{\mathbb{Q}})$ for geometric VHS).
- Reduction of complete reducibility of $\mathbb{V}_{\mathbb{Q}}$ to the fixed-part theorem on $\underline{\operatorname{End}}(\mathbb{V}_{\mathbb{Q}})$ and on exterior powers $\bigwedge^r \mathbb{V}_{\mathbb{Q}}$ (Deligne 1971, §4.2, Theorem 4.2.6; Schmid 1973, Theorem 7.22). To apply the criterion (4.2.2) below to clause 3 by this route, restrict to rationalizations of integral families; polarizability alone does not supply an invariant full lattice.

- Define, for a connected topological space $S$, a continuous family of $\mathbb Q$-Hodge structures on $S$ as a local system $H_{\mathbb Q}$ of $\mathbb Q$-vector spaces on $S$ with a $\mathbb Q$-Hodge structure on each fibre $(H_{\mathbb Q})_s$ varying continuously with $s$, and, for a strictly full subcategory $\mathcal C$ of the category of these families, the conditions: (4.2.2.1) $\mathcal C$ is stable under direct factors, direct sums and tensor products and contains the constant Tate families $\mathbb Q(n)$, $n\in\mathbb Z$; (4.2.2.2) every homogeneous member of $\mathcal C$ (one of a single weight $n$) is polarizable; (4.2.2.3) for every $H$ in $\mathcal C$ there is a local system $H_{\mathbb Z}$ of free $\mathbb Z$-modules with $H_{\mathbb Z}\otimes\mathbb Q\cong H_{\mathbb Q}$; (4.2.2.4) for every $H$ in $\mathcal C$, the largest constant local subsystem $H^0$ of $H$ is a constant family of Hodge substructures of $H$ (Deligne, 1971, §4.2, (4.2.1) and (4.2.2), pp. 43–44).
- **Convention for the next two items.** Schemes are complex schemes of finite type, and local systems, continuous families of Hodge structures and monodromy are taken on their analytifications.
- Prove that for a proper smooth morphism $f\colon X\to S$ to a reduced connected separated complex scheme $S$ of finite type, the largest constant local subsystem $(R^nf_*\mathbb Q)^0$ of $R^nf_*\mathbb Q$ is at each $s\in S(\mathbb C)$ (using the analytic topology on the complex points) a Hodge substructure of $H^n(X_s,\mathbb Q)$, and the induced Hodge structure on $H^0(S,R^nf_*\mathbb Q)$ does not depend on $s$ (Deligne, 1971, §4.1, Corollary 4.1.2 and its proof, p. 42).
- Prove that for a smooth connected complex scheme $S$, the category of continuous families of $\mathbb Q$-Hodge structures on $S$ that underlie a family of Hodge structures (a Hodge filtration $F$ varying holomorphically with $\nabla F^p\subseteq\Omega^1_S\otimes F^{p-1}$) and whose homogeneous direct factors are polarizable and whose underlying rational local systems admit a monodromy-stable full $\mathbb Z$-lattice satisfies (4.2.2.1), (4.2.2.2) and (4.2.2.3) (stated without proof in Deligne, 1971, footnote to Theorem 4.2.6, p. 45).
- Prove that a subcategory $\mathcal C$ satisfying (4.2.2.1) and (4.2.2.2) is a semisimple abelian subcategory of the abelian category of continuous families of $\mathbb Q$-Hodge structures on $S$ (Deligne, 1971, §4.2, Lemma 4.2.3(i) and its proof, p. 44).
- Prove that such a subcategory contains, with $H$, $H_1$ and $H_2$, the dual $H^*$, the exterior powers $\bigwedge^kH$ and $\underline{\operatorname{Hom}}(H_1,H_2)$ (Deligne, 1971, §4.2, Lemma 4.2.3(ii) and its proof, p. 44).
- Let $H$ be in a category satisfying (4.2.2), let $V$ be a rank-one complex local subsystem of $H_{\mathbb C}$ with $V^{\otimes n}$ trivial for some integer $n\ge1$, and let $L\subseteq H_{\mathbb C}\otimes_{\mathbb C}\mathcal C^0_S$ be the continuous line subbundle spanned by $V$, where $\mathcal C^0_S$ is the sheaf of continuous complex functions. Prove that for every $t\in\mathbb C^\times$, acting on $H^{p,q}$ by $t^p\bar t^{\,q}$, the line subbundle $tL$ is again spanned by a rank-one local subsystem of $H_{\mathbb C}$ (Deligne, 1971, §4.2, Lemma 4.2.7 and its proof, p. 46).
- Prove that if $S$ is connected, locally connected and locally simply connected with base point $s$ and $\mathcal C$ satisfies (4.2.2), then for every $H$ in $\mathcal C$ the representation of $\pi_1(S,s)$ on the fibre $(H_{\mathbb Q})_s$ is semisimple (Deligne, 1971, §4.2, Theorem 4.2.6, p. 45, and its proof, p. 46).
- Prove that under the same hypotheses the algebra $A$ of endomorphisms of the local system $H_{\mathbb Q}$ is semisimple and carries a $\mathbb Q$-Hodge structure for which $A\otimes H_s\to H_s$ is a morphism of Hodge structures at every $s$. This is only the existence assertion of Corollary 4.2.8(i), not the uniqueness of that Hodge structure (Deligne, 1971, §4.2, Corollary 4.2.8(i) and its proof, pp. 46–47).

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
