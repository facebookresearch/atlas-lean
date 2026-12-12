# Simultaneous Conjugacy Search Problem

Given two $k$-tuples $(x_1, \dots, x_k)$ and $(y_1, \dots, y_k)$ in a non-abelian group $G$ satisfying $y_i = s x_i s^{-1}$ for a single secret $s \in G$, the Simultaneous Conjugacy Search Problem ($k$-SCSP) asks to recover a common conjugator $s' \in G$.

Let $G$ be a finitely generated non-abelian group, let $k \ge 1$, and let $H \le G$ be a designated subgroup (possibly $H = G$).

Given a $k$-tuple $\bar{x} = (x_1, \dots, x_k) \in G^k$ and its simultaneous conjugate $\bar{y} = (s x_1 s^{-1}, \dots, s x_k s^{-1}) \in G^k$ for a secret $s \in H$, the *$k$-Simultaneous Conjugacy Search Problem* ($k$-$\mathrm{SCSP}(G, H)$) asks to find an element $s' \in H$ (or $s' \in G$ in the unrestricted form) such that

$$
s' x_i (s')^{-1} = y_i \qquad \text{for every } i \in \{1, \dots, k\}.
$$

## Depends on

- [Conjugacy Search Problem in a finitely generated group](conjugacy-search-problem.md)

## Proof depends on

None.

## Sources

- I. Anshel, M. Anshel, and D. Goldfeld, "An Algebraic Method for Public-Key Cryptography", *Mathematical Research Letters* 6(3), 1999, Section 2 ([DOI 10.4310/MRL.1999.v6.n3.a3](https://doi.org/10.4310/MRL.1999.v6.n3.a3)).
- A. Myasnikov, V. Shpilrain, and A. Ushakov, *Non-commutative Cryptography and Complexity of Group-theoretic Problems*, Mathematical Surveys and Monographs 177, American Mathematical Society, 2011, Section 4.5 ([DOI 10.1090/surv/177](https://doi.org/10.1090/surv/177)).
