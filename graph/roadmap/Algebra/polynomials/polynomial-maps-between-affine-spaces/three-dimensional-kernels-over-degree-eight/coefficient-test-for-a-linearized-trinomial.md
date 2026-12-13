# Three-dimensional kernels of linearized trinomials over a degree-eight extension

Let $q$ be a prime power, let $E=\mathbb F_{q^8}$, and choose a generator $\sigma$ of $\operatorname{Gal}(E/\mathbb F_q)$. For $a,b\in E$, define the $\mathbb F_q$-linear map $L:E\to E$ by

$$L(x)=ax+b\sigma(x)-\sigma^3(x).$$

Here $\sigma^j$ means $j$ iterations of the automorphism. The kernel consists of the zeros of $L$ **in $E$**. Write $N=N_{E/\mathbb F_q}$ for the field norm and regard $\mathbb F_{q^2}$ as the quadratic subfield of $E$.

In the **$n=8$ case of Proposition 6.1**, Santonastaso and Zullo prove that $\dim_{\mathbb F_q}\ker L=3$ if and only if all three conditions hold:

1. $N(a)=1$.
2. $q\equiv 0$ or $2\pmod 3$.
3. There exists $\alpha\in\mathbb F_{q^2}$ such that $\alpha^2+\alpha+1=0$ and $b=-\alpha/(\sigma^6(a)\sigma^3(a))$.

The first condition makes the denominator nonzero. In characteristic three the quadratic is $(T-1)^2$, so the third condition uses $\alpha=1$, not an element of multiplicative order three.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md) gives the finite fields in the statement; $\sigma$ fixes $\mathbb F_q$ and its restriction to $\mathbb F_{q^2}$ is the nonidentity automorphism over $\mathbb F_q$.
- [Linear map](../../../modules/linear-map.md) supplies the notion of kernel over the base field: it is the $\mathbb F_q$-subspace of elements sent to zero.
- [Norm in a tensor product with a Galois extension](../../../../FieldTheory/galois-theory/algebra-map-norm-eq-prod-map-alg-equiv.md), specialized to the base field itself, gives $N(a)=\prod_{i=0}^7\sigma^i(a)$.

## Proof depends on

- The norm constraint in Theorem 1.1, recalled by the authors, gives $N(a)=1$ when the kernel attains dimension three.
- Specializing Theorem 1.4 to degree three and extension degree eight gives system (20), an equivalent test on $a,b$ and their conjugates.
- In (23), $u=N_{E/\mathbb F_{q^2}}(b)$ satisfies $u+\sigma(u)=-1$ and $u\sigma(u)=1$; separating the repeated root from the two conjugate roots and using the remaining coefficient relation yields the two congruence cases and the stated values of $b$.

## Expansion

To formalize this case, specialize the coefficient equations and reduce them to the norm and quadratic tests, keeping the repeated root in characteristic three.

## Related results

- [Counting roots with a twisted companion matrix](https://github.com/facebookresearch/atlas-lean/blob/6e1681833e4d39167fb61dfa73170464a1cc23ee/graph/roadmap/Algebra/polynomials/polynomial-maps-between-affine-spaces/root-counts-from-twisted-companion-matrices/root-counts.md) (#44065) obtains a kernel dimension from a matrix; the criterion here is directly in terms of the two coefficients.
- [The adjugate of a linearized polynomial with one-dimensional kernel](https://github.com/facebookresearch/atlas-lean/blob/74b21fce9e26fd2affe376a50679ad8779569825/graph/roadmap/Algebra/polynomials/polynomial-maps-between-affine-spaces/adjugates-of-linearized-polynomials/one-dimensional-kernel.md) (#42836) describes the adjugate in a different kernel dimension.

## Sources

- Paolo Santonastaso and Ferdinando Zullo, [*Linearized trinomials with maximum kernel*](https://doi.org/10.1016/j.jpaa.2021.106842), *Journal of Pure and Applied Algebra* **226** (2022), no. 3, article 106842; Zbl 1520.11100. Locators for [arXiv:2012.14861v2](https://arxiv.org/abs/2012.14861v2): notation and Theorem 1.1, pp. 1–2; Theorem 1.4, pp. 3–4; Proposition 6.1, final case, and (20), p. 21; (23), p. 22; conclusion, pp. 22–23.
