# Non-abelian Diffie–Hellman conjugacy and decomposition problems

Key-agreement schemes in non-abelian groups rely on the Conjugacy Diffie–Hellman (CDH) problem for commuting subgroups, the two-sided Decomposition Search Problem $y = a x b$, and the commutator key-recovery problem for $a b a^{-1} b^{-1}$.

Let $G$ be a finitely generated non-abelian group and let $A, B \le G$ be two finitely generated subgroups.

1. **Non-abelian Conjugacy Diffie–Hellman Problem ($\mathrm{CDH}(G, A, B)$):** Assuming $A$ and $B$ commute elementwise ($a b = b a$ for all $a \in A, b \in B$), given $(x, a x a^{-1}, b x b^{-1})$ with $x \in G$, $a \in A$, and $b \in B$, compute the double conjugate $(a b) x (a b)^{-1} = a (b x b^{-1}) a^{-1} = b (a x a^{-1}) b^{-1}$.
2. **Decomposition Search Problem ($\mathrm{DSP}(G, A, B)$):** Given $(x, y) \in G \times G$ promised to satisfy $y = a x b$ for some $a \in A$ and $b \in B$, find any pair $(a', b') \in A \times B$ such that

$$
a' x b' = y \quad \text{in } G.
$$

3. **Commutator Key-Recovery Problem:** Given generating tuples $\bar{a} = (a_1, \dots, a_r)$ of $A$, $\bar{b} = (b_1, \dots, b_s)$ of $B$, and the left-conjugated tuples $b \bar{a} b^{-1}$ and $a \bar{b} a^{-1}$ for secret $a \in A, b \in B$, compute the commutator $a b a^{-1} b^{-1}$.

## Depends on

- [Conjugacy Search Problem in a finitely generated group](conjugacy-search-problem.md)
- [Simultaneous Conjugacy Search Problem](simultaneous-conjugacy-search-problem.md)

## Proof depends on

None.

## Sources

- K. H. Ko, S. J. Lee, J. H. Cheon, J. W. Han, J. Kang, and C. Park, "New Public-Key Cryptosystem Using Braid Groups", *CRYPTO 2000*, LNCS 1880, Springer, 2000, Section 2.2 ([DOI 10.1007/3-540-44598-6_10](https://doi.org/10.1007/3-540-44598-6_10)).
- A. Myasnikov, V. Shpilrain, and A. Ushakov, *Non-commutative Cryptography and Complexity of Group-theoretic Problems*, Mathematical Surveys and Monographs 177, American Mathematical Society, 2011, Section 4.2 ([DOI 10.1090/surv/177](https://doi.org/10.1090/surv/177)).
