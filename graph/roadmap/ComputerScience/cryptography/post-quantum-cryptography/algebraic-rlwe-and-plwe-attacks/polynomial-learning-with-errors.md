# Polynomial Learning With Errors (Poly-LWE)

Given a monic irreducible polynomial $f(x) \in \mathbb{Z}[x]$ of degree $n$, an integer modulus $q \ge 2$, and a narrow error distribution $\chi$ on $\mathbb{Z}^n$, the Polynomial-LWE (PLWE) problem asks to recover a secret $s \in R_q = \mathbb{Z}_q[x]/(f(x))$ or distinguish samples $(a_i, a_i s + e_i \bmod q)$ from uniform.

Let $f(x) \in \mathbb{Z}[x]$ be a monic irreducible polynomial of degree $n \ge 1$, let $R = \mathbb{Z}[x]/(f(x))$, let $q \ge 2$ be an integer modulus, and write $R_q = R / qR \cong \mathbb{Z}_q[x]/(f(x))$. Let $\chi$ be a discrete probability distribution on $R$ whose polynomial coefficients in the power basis $\{1, x, \dots, x^{n-1}\}$ are small (for example, independent discrete Gaussians of width $\sigma > 0$).

Fix a secret $s \in R_q$. The **PLWE distribution** $A_{s, \chi}^{\mathrm{PLWE}}$ outputs pairs $(a, b) \in R_q \times R_q$ obtained by sampling $a \leftarrow U(R_q)$ uniformly at random, sampling $e \leftarrow \chi$, and setting

$$
b = a \cdot s + e \pmod{q} \quad \text{in } R_q.
$$

- **Search-PLWE:** Given polynomially many independent samples from $A_{s, \chi}^{\mathrm{PLWE}}$, recover $s \in R_q$.
- **Decision-PLWE:** Distinguish between polynomially many samples from $A_{s, \chi}^{\mathrm{PLWE}}$ and uniformly random pairs in $R_q \times R_q$.

Whereas dual Ring-LWE samples errors in the canonical (Minkowski) embedding of the dual ideal $\mathcal{O}_K^\vee$ of $K = \mathbb{Q}[x]/(f(x))$, PLWE samples errors directly in the power-basis coefficients of $\mathbb{Z}[x]/(f(x))$, and the two problems are equivalent up to the geometric distortion between those two embeddings when $\mathcal{O}_K = \mathbb{Z}[\alpha]$ is monogenic.

## Depends on

- [Hardness of Ring-LWE from worst-case problems on ideal lattices](../../public-key/isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/ring-lwe-hardness.md)
- [The negacyclic ring $\mathbb{Z}_q[X]/(X^n+1)$](../../public-key/lattice-and-code-based-cryptography/lattice-problems/negacyclic-ring.md)

## Proof depends on

None.

## Sources

- D. Stehlé, R. Steinfeld, K. Tanaka, and K. Xagawa, "Efficient public key encryption based on ideal lattices", in *ASIACRYPT 2009*, Lecture Notes in Computer Science 5912, Springer, 2009, pp. 617–635, [doi:10.1007/978-3-642-10366-7_36](https://doi.org/10.1007/978-3-642-10366-7_36).
- Y. Elias, K. E. Lauter, E. Ozman, and K. E. Stange, "Ring-LWE cryptography for the number theorist", in *Directions in Number Theory*, Association for Women in Mathematics Series 3, Springer, 2016, pp. 271–290, [doi:10.1007/978-3-319-30976-7_9](https://doi.org/10.1007/978-3-319-30976-7_9) (arXiv:1508.01375v2, Section 2).
