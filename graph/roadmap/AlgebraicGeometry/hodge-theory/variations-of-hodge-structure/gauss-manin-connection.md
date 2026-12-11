# Gauss–Manin connection

For a smooth proper morphism $f : \mathcal{X} \to S$ of complex manifolds, the Gauss–Manin connection $\nabla^{\mathrm{GM}}$ is the canonical flat holomorphic connection on $\mathcal{H}^k = R^k f_* \mathbb{C} \otimes_{\mathbb{C}} \mathcal{O}_S \cong \mathbb{R}^k f_* \Omega^\bullet_{\mathcal{X}/S}$ whose flat sections are the locally constant cohomology classes.

Let $f : \mathcal{X} \to S$ be a smooth proper holomorphic submersion of complex manifolds whose fibers $X_s = f^{-1}(s)$ are compact Kähler (for instance, a smooth projective morphism). By Ehresmann's fibration theorem, $f$ is locally $C^\infty$-trivial, so for each integer $k \ge 0$ the higher direct image $\mathbb{V}_{\mathbb{Z}} = R^k f_* \mathbb{Z}$ is a local system of finitely generated abelian groups on $S$, and $\mathcal{H}^k = (R^k f_* \mathbb{C}) \otimes_{\mathbb{C}} \mathcal{O}_S$ is a holomorphic vector bundle canonically isomorphic via the relative holomorphic Poincaré lemma to the relative hypercohomology bundle $\mathbb{R}^k f_* \Omega^\bullet_{\mathcal{X}/S}$.

The **Gauss–Manin connection** is the unique flat holomorphic connection

$$\nabla^{\mathrm{GM}} : \mathcal{H}^k \longrightarrow \mathcal{H}^k \otimes_{\mathcal{O}_S} \Omega^1_S$$

satisfying $\nabla^{\mathrm{GM}}(v \otimes g) = v \otimes dg$ for local sections $v$ of $R^k f_* \mathbb{C}$ and $g$ of $\mathcal{O}_S$.

**Algebraic (Katz–Oda) description.** Filter the absolute holomorphic de Rham complex $\Omega^\bullet_{\mathcal{X}}$ by the Koszul filtration $L^r \Omega^\bullet_{\mathcal{X}} = \operatorname{im}(f^* \Omega^r_S \otimes_{\mathcal{O}_{\mathcal{X}}} \Omega^{\bullet-r}_{\mathcal{X}} \to \Omega^\bullet_{\mathcal{X}})$, whose graded quotients are $\mathrm{Gr}^r_L \Omega^\bullet_{\mathcal{X}} \cong f^* \Omega^r_S \otimes \Omega^{\bullet-r}_{\mathcal{X}/S}$. The connecting differential $d_1 : E_1^{0,k} \to E_1^{1,k}$ of the associated Leray–Koszul spectral sequence

$$E_1^{r,q} = \Omega^r_S \otimes_{\mathcal{O}_S} \mathbb{R}^q f_* \Omega^\bullet_{\mathcal{X}/S} \Longrightarrow \mathbb{R}^{r+q} f_* \Omega^\bullet_{\mathcal{X}}$$

coincides with $\nabla^{\mathrm{GM}} : \mathcal{H}^k \to \Omega^1_S \otimes_{\mathcal{O}_S} \mathcal{H}^k$.

## Depends on

- [Polarized variation of Hodge structure](variation-of-hodge-structure.md)
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Cohomological Serre spectral sequence](../../../Topology/algebraic-topology/spectral-sequences/cohomological-serre-spectral-sequence.md)

## Proof depends on

- [Polarized variation of Hodge structure](variation-of-hodge-structure.md)
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Cohomological Serre spectral sequence](../../../Topology/algebraic-topology/spectral-sequences/cohomological-serre-spectral-sequence.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §9.2.1–§9.2.2, Definition 9.13 and Proposition 9.14.
- N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to parameters*, [J. Math. Kyoto Univ. 8 (1968), 199–213](https://doi.org/10.1215/kjm/1250524135), §2–§3, Theorem.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §5.1–§5.2, Theorem 5.2.3.
