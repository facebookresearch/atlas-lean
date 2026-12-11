# Hodge locus of a variation of Hodge structure

For a polarized variation of integral Hodge structure $\mathbb{V}$ of even weight $2p$ over a complex manifold $S$, the Hodge locus is the countable union of local analytic subvarieties where a flat integral section becomes a $(p,p)$-Hodge class, with tangent space governed by Griffiths transversality.

Let $(\mathbb{V}_{\mathbb{Z}}, \mathcal{F}^\bullet, Q)$ be a polarized variation of integral Hodge structure of even weight $2p$ ($p \ge 0$) over a connected complex manifold $S$. For any simply connected open subset $U \subseteq S$ and any nonzero flat section $\lambda \in \mathbb{V}_{\mathbb{Z}}(U)$ that is not globally of type $(p,p)$ on all of $U$, define the local **Hodge locus** (or **Noether–Lefschetz locus**) attached to $\lambda$ by

$$S_\lambda = \bigl\{s \in U : \lambda_s \in \mathcal{F}^p \mathcal{V}_s\bigr\} = \bigl\{s \in U : \bar\lambda_s = 0 \in \mathcal{V}_s / \mathcal{F}^p \mathcal{V}_s\bigr\}.$$

Because $\mathcal{F}^p \mathcal{V} \subseteq \mathcal{V}$ is a holomorphic subbundle and $\lambda$ is a holomorphic (in fact flat) section of $\mathcal{V}|_U$, $S_\lambda$ is a closed complex analytic subvariety of $U$. The global **Hodge locus** $\mathrm{HL}(\mathbb{V}) \subseteq S$ is the countable union of all proper local loci $S_\lambda$ as $U$ ranges over a countable basis of simply connected opens and $\lambda$ ranges over non-constant-Hodge integral sections on $U$.

**Infinitesimal tangent space and codimension bound.** At any point $s \in S_\lambda$, let $\bar\nabla(\lambda_s) : T_{S, s} \to \mathcal{H}^{p-1, p+1}_s$ be the linear map obtained by applying the graded Gauss–Manin / Higgs map $\bar\nabla : \mathcal{H}^{p,p}_s \to \mathcal{H}^{p-1, p+1}_s \otimes \Omega^1_{S,s}$ to $\lambda_s$. By Griffiths transversality:

1. The Zariski tangent space of the analytic scheme $S_\lambda$ at $s$ is $T_s S_\lambda = \ker\bigl(\bar\nabla(\lambda_s) : T_{S,s} \to \mathcal{H}^{p-1, p+1}_s\bigr)$.
2. Every irreducible component $Z$ of $S_\lambda$ through $s$ satisfies the **expected codimension bound**

$$\operatorname{codim}_S(Z) \le h^{p-1, p+1} = \dim_{\mathbb{C}} \mathcal{H}^{p-1, p+1}_s.$$

## Depends on

- [Polarized variation of Hodge structure](../variations-of-hodge-structure/variation-of-hodge-structure.md)
- [Griffiths transversality for geometric variations of Hodge structure](../variations-of-hodge-structure/griffiths-transversality-for-geometric-vhs.md)

## Proof depends on

- [Polarized variation of Hodge structure](../variations-of-hodge-structure/variation-of-hodge-structure.md)
- [Griffiths transversality for geometric variations of Hodge structure](../variations-of-hodge-structure/griffiths-transversality-for-geometric-vhs.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), Cambridge Studies in Advanced Mathematics 77, Cambridge University Press, 2003, §5.3.1, Lemma 5.13.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §15.1, pp. 429–432.
- C. Voisin, *Hodge loci*, in *Handbook of Moduli, Vol. III*, Adv. Lect. Math. 26, International Press, 2013, pp. 507–546 (also in [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), §5.3).
