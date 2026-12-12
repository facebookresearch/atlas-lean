# Griffiths transversality for geometric variations of Hodge structure

For any smooth proper Kähler family $f : \mathcal{X} \to S$, the Hodge subbundles $\mathcal{F}^p \mathcal{H}^k$ vary holomorphically and satisfy Griffiths transversality $\nabla^{\mathrm{GM}}(\mathcal{F}^p \mathcal{H}^k) \subseteq \mathcal{F}^{p-1} \mathcal{H}^k \otimes \Omega^1_S$, with graded Higgs map given by cup product with the Kodaira–Spencer class.

Let $f : \mathcal{X} \to S$ be a smooth proper morphism of complex manifolds whose fibers $X_s$ are compact Kähler manifolds, and fix $k \ge 0$. For each $p \in \mathbb{Z}$, let $\mathcal{F}^p \mathcal{H}^k = \mathbb{R}^k f_* (\Omega^{\ge p}_{\mathcal{X}/S}) \subseteq \mathbb{R}^k f_* (\Omega^\bullet_{\mathcal{X}/S}) = \mathcal{H}^k$ be the relative brutal Hodge filtration. Then:

1. **Holomorphicity and local freeness.** The relative Frölicher spectral sequence degenerates at $E_1$, the sheaves $R^q f_* \Omega^p_{\mathcal{X}/S}$ and $\mathcal{F}^p \mathcal{H}^k$ are locally free $\mathcal{O}_S$-modules of finite rank commuting with base change, and $\mathcal{F}^p \mathcal{H}^k / \mathcal{F}^{p+1} \mathcal{H}^k \cong R^{k-p} f_* \Omega^p_{\mathcal{X}/S}$.
2. **Griffiths transversality.** The Gauss–Manin connection satisfies

$$\nabla^{\mathrm{GM}}(\mathcal{F}^p \mathcal{H}^k) \subseteq \mathcal{F}^{p-1} \mathcal{H}^k \otimes_{\mathcal{O}_S} \Omega^1_S \qquad (\forall p \in \mathbb{Z}).$$

3. **Kodaira–Spencer identification.** For each $p + q = k$, the induced $\mathcal{O}_S$-linear map on graded quotients

$$\bar\nabla^{p,q} : R^q f_* \Omega^p_{\mathcal{X}/S} \longrightarrow R^{q+1} f_* \Omega^{p-1}_{\mathcal{X}/S} \otimes_{\mathcal{O}_S} \Omega^1_S$$

equals contraction and cup product with the **Kodaira–Spencer map** $\rho : T_S \to R^1 f_* T_{\mathcal{X}/S}$: for every tangent vector $v \in T_{S,s}$ and $\alpha \in H^q(X_s, \Omega^p_{X_s})$, $\bar\nabla^{p,q}_v(\alpha) = \rho(v) \smile \alpha \in H^{q+1}(X_s, \Omega^{p-1}_{X_s})$ (up to the fixed sign convention of the Koszul connecting map).

When $f$ is projective with relative hyperplane class $\omega \in H^0(S, R^2 f_* \mathbb{Z})$, the primitive local system $P^k f_* \mathbb{Z}$ together with $\mathcal{F}^\bullet$ and $Q_k$ forms a polarized variation of integral Hodge structure of weight $k$.

## Depends on

- [Gauss–Manin connection](gauss-manin-connection.md)
- [Polarized variation of Hodge structure](variation-of-hodge-structure.md)
- [Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma](../kahler-hodge-theory/frolicher-degeneration-and-ddbar-lemma.md)

## Proof depends on

- [Gauss–Manin connection](gauss-manin-connection.md)
- [Polarized variation of Hodge structure](variation-of-hodge-structure.md)
- [Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma](../kahler-hodge-theory/frolicher-degeneration-and-ddbar-lemma.md)
- [Polarized Hodge structures](../kahler-hodge-theory/polarized-hodge-structures.md)

## Sources

- P. A. Griffiths, *Periods of integrals on algebraic manifolds, II (Local study of the period mapping)*, [Amer. J. Math. 90 (1968), 805–865](https://doi.org/10.2307/2373485), Theorem 1.27 and §2.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §10.2.1, Theorem 10.21 and §10.2.2, Theorem 10.27.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §5.3, Theorem 5.3.4.
