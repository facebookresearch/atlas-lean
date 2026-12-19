# Conjugacy Search Problem in a finitely generated group

Given a finitely generated group $G$ with efficient normal forms and a pair of conjugate elements $(x, y) \in G \times G$ promised to satisfy $y = s x s^{-1}$, the Conjugacy Search Problem (CSP) asks to recover any conjugator $s' \in G$ with $y = s' x (s')^{-1}$.

Let $G = \langle S \mid R \rangle$ be a finitely generated non-abelian group equipped with an efficient word representation (and normally a polynomial-time word problem). Fix a family of sampling distributions $(\mathcal{D}_x, \mathcal{D}_s)$ over $G$ parameterized by a security parameter $\lambda$ (typically uniform random words of length $\ell(\lambda)$ in $S \cup S^{-1}$).

1. **Conjugacy Search Problem ($\mathrm{CSP}(G, \mathcal{D}_x, \mathcal{D}_s)$):** Sample $x \leftarrow \mathcal{D}_x$ and $s \leftarrow \mathcal{D}_s$, set $y = s x s^{-1}$ (presented in canonical normal form or after rewriting so $s$ is not leaked syntactically), and give $(x, y)$ to an adversary $\mathcal{A}$. The adversary succeeds if it outputs any $s' \in G$ such that

$$
s' x (s')^{-1} = y \quad \text{in } G.
$$

2. **Subgroup-restricted CSP:** Given additionally a finitely generated subgroup $H \le G$ from which $s \leftarrow \mathcal{D}_s$ is sampled, require the output $s'$ to satisfy $s' \in H$ and $s' x (s')^{-1} = y$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Myasnikov, V. Shpilrain, and A. Ushakov, *Non-commutative Cryptography and Complexity of Group-theoretic Problems*, Mathematical Surveys and Monographs 177, American Mathematical Society, 2011, Chapters 1 and 4, Section 4.1 ([DOI 10.1090/surv/177](https://doi.org/10.1090/surv/177)).
- K. H. Ko, S. J. Lee, J. H. Cheon, J. W. Han, J. Kang, and C. Park, "New Public-Key Cryptosystem Using Braid Groups", *CRYPTO 2000*, LNCS 1880, Springer, 2000, Section 2 ([DOI 10.1007/3-540-44598-6_10](https://doi.org/10.1007/3-540-44598-6_10)).
