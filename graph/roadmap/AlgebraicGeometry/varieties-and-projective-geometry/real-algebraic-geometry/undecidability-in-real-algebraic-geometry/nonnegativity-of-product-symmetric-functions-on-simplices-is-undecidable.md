# Nonnegativity of multihomogeneous product symmetric functions on products of the infinite simplex is undecidable

No algorithm decides whether a multihomogeneous polynomial in the power sums of several groups of countably many variables is nonnegative on the product of copies of the infinite probability simplex.

**Setting (Acevedo, Blekherman, Debus and Riener).** Let $\Delta = \{x \in \mathbb{R}_{\ge 0}^{\mathbb{N}} : \sum_{i \in \mathbb{N}} x_i = 1\}$ be the infinite probability simplex, $p_m = \sum_{i \in \mathbb{N}} x_i^m$ the power sum function and $e_m = \sum_{I \subset \mathbb{N}, |I| = m} \prod_{i \in I} x_i$ the elementary symmetric function in countably many variables; a symmetric function is a polynomial expression in the $p_m$, or equivalently in the $e_m$. For $k$ pairwise disjoint groups of countably many variables, a *product symmetric function* is a polynomial expression in the power sums $p_{m,(1)}, \dots, p_{m,(k)}$, $m \ge 1$, where $p_{m,(i)}$ is the $m$-th power sum in the $i$-th group; it is *multihomogeneous* if it is homogeneous in each group of variables.

**Theorem (Acevedo, Blekherman, Debus and Riener).** The following problem is undecidable: given a positive integer $k$ and a multihomogeneous product symmetric function $f$ in $k$ pairwise disjoint groups of variables, is $f$ nonnegative on $\Delta^k$? (Theorem 6.6 of arXiv:2303.09512v2.)

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Some multi-stack machine has an undecidable halting set](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## Expansion

The source shows that the lower boundary of the convex hull of the image of the infinite probability simplex under $(2e_2, 6e_3)$ coincides with that of the set $R$ used by Hatami and Norine (Proposition 5.4), with vertices $\left(\frac{n-1}{n}, \frac{(n-1)(n-2)}{n^2}\right)$ (in the proof of Theorem 6.6). Following Hatami and Norine, nonnegativity of an integer polynomial on $\mathbb{N}^k$, undecidable by Matiyasevich's theorem, reduces to nonnegativity on $R^k$ and so to this problem. A complete expansion links a page for the reduction of Hatami and Norine (undecidability of linear inequalities between graph homomorphism densities, through nonnegativity of polynomials on the set $R^k$).

## Sources

- J. Acevedo, G. Blekherman, S. Debus and C. Riener, "The Wonderful Geometry of the Vandermonde map", *Foundations of Computational Mathematics* 26(4):2005–2051, 2026 (online 2025), doi:[10.1007/s10208-025-09718-6](https://doi.org/10.1007/s10208-025-09718-6); read as arXiv:2303.09512v2 ([arXiv](https://arxiv.org/abs/2303.09512v2)), whose numbering is used: Proposition 5.4, the definitions at the start of Section 6.1, and Theorem 6.6 with its proof.
- H. Hatami and S. Norine, "Undecidability of linear inequalities in graph homomorphism densities", *Journal of the American Mathematical Society* 24(2):547–565, 2011, doi:[10.1090/S0894-0347-2010-00687-X](https://doi.org/10.1090/S0894-0347-2010-00687-X), whose reduction is adapted; not read, cited beside the source above.
