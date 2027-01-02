# Siegel's reduction theorem

Let $g \ge 1$ be an integer. The integral symplectic group $\operatorname{Sp}_{2g}(\mathbb{Z})$
acts on the Siegel upper half space $\mathfrak{S}_g$ of symmetric complex $g \times g$ matrices
with positive definite imaginary part by

$$\gamma \cdot \tau = (A\tau + B)(C\tau + D)^{-1}, \qquad
\gamma = \begin{pmatrix} A & B \\ C & D \end{pmatrix},$$

where the four blocks have size $g \times g$. A matrix $\Omega = X + iY \in \mathfrak{S}_g$,
with $X$ and $Y$ real, is **Siegel reduced** if it satisfies all three conditions below, with
indices starting at $1$:

1. $\det\operatorname{Im}(\delta \cdot \Omega) \le \det Y$ for every
   $\delta \in \operatorname{Sp}_{2g}(\mathbb{Z})$.
2. $|X_{ij}| \le 1/2$ for all $i,j$.
3. For $1 \le k \le g$ and $v \in \mathbb{Z}^g$ with $\gcd(v_k,\ldots,v_g)=1$,
   $v^{\mathsf T}Yv \ge Y_{kk}$. Also $Y_{k,k+1} \ge 0$ for $1 \le k < g$.

Every orbit meets Siegel's fundamental domain $\mathfrak{F}_g$, the set of these reduced matrices.
That is, each $\tau \in \mathfrak{S}_g$ can be written as $\tau = \gamma \cdot \Omega$ with
$\gamma \in \operatorname{Sp}_{2g}(\mathbb{Z})$ and $\Omega \in \mathfrak{F}_g$.

## Depends on

- [The Siegel upper half space](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [The integral symplectic group](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/sp.md)
- [The fractional linear transformation](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/smul.md)
- [Siegel's fundamental domain](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/fundamental-domain.md):
  [maximal determinant of the imaginary part (S. 1)](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/siegel-s1.md),
  [bounds on the real part (S. 2)](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/siegel-s2.md)
  and [Minkowski reduction with the adjacent sign conditions (S. 3)](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/siegel-s3.md)

## Proof depends on

- [The action of the symplectic group on the Siegel upper half space](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/smul-properties-of-mem-sp.md)
- [The determinant of the imaginary part after the action](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/det-map-im-smul.md)
- [Factorization of a positive definite matrix as a Gram matrix](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/exists-eq-transpose-mul-self.md)
- [The Gram determinant as a sum of squared minors](../../../LinearAlgebra/determinants-and-matrix-identities/compound/gram-det-eq-sum-minors.md)
- [The Cauchy–Binet formula](../../../LinearAlgebra/determinants-and-matrix-identities/compound/det-mul-eq-sum-minors.md)
- [Finiteness of the integral vectors of bounded quadratic form](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/finite-set-of-le.md)
- [A highest point of a Siegel orbit](highest-point-of-a-siegel-orbit.md)
- [Minkowski reduction with adjacent signs](minkowski-reduction-with-adjacent-signs.md)
- For $U\in\operatorname{GL}_g(\mathbb Z)$ the block diagonal matrix with blocks $U^{\mathsf T},U^{-1}$ is symplectic. For integral symmetric $N$ the upper block triangular matrix with identity diagonal blocks and upper right block $N$ is symplectic.
- Each real number differs from an integer by at most $1/2$.

## Expansion

Start at a highest point. Apply the block diagonal action $\Omega\mapsto U^{\mathsf T}\Omega U$ to reduce the imaginary part, then subtract a symmetric integral matrix by rounding the real part on and above the diagonal and reflecting. The first action multiplies the determinant of the imaginary part by $(\det U)^2=1$ and the second leaves the imaginary part unchanged. Thus the point still has maximal height in the same orbit. Invert the composite action to obtain the stated direction of the orbit identity.

## Sources

- J.-H. Yang, *Theory of the Siegel Modular Variety*, survey, read in
  [arXiv:0706.4268v2](https://arxiv.org/abs/0706.4268v2) (25 July 2007): §1, p. 2, (1.1) and the
  definition of $\Gamma_g$; §4, p. 9, (M.1)–(M.2) and (R1), and p. 10, (S.1)–(S.3) and (F1).
  Yang's (S.2) and (S.3) are S. 3 and S. 2 here, respectively. The arXiv record lists the survey
  in *Proceedings of the International Conferences on Number Theory and Cryptography*, Hindustan
  Book Agency (2009), 219–278.
