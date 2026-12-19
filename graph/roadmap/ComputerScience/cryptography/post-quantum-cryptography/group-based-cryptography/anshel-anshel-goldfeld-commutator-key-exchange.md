# Anshel–Anshel–Goldfeld commutator key-exchange protocol

The Anshel–Anshel–Goldfeld (AAG) protocol achieves key agreement over an arbitrary non-abelian platform group $G$ without commuting subgroups by exchanging left-conjugated tuples of public subgroup generators to compute the shared commutator $a b a^{-1} b^{-1}$.

Let $G$ be a finitely generated non-abelian group with an efficient canonical normal form. Publish two finite generating tuples

$$
\bar{a} = (a_1, \dots, a_r) \in G^r, \qquad \bar{b} = (b_1, \dots, b_s) \in G^s,
$$

generating finitely generated subgroups $A = \langle a_1, \dots, a_r \rangle$ and $B = \langle b_1, \dots, b_s \rangle$ of $G$, which need **not** commute.

1. **Private keys:** Alice picks a secret word $a = a_{i_1}^{\varepsilon_1} \cdots a_{i_L}^{\varepsilon_L} \in A$ ($\varepsilon_t \in \{\pm 1\}$); Bob picks a secret word $b = b_{j_1}^{\delta_1} \cdots b_{j_M}^{\delta_M} \in B$ ($\delta_t \in \{\pm 1\}$).
2. **Public messages:** Alice sends the $s$-tuple of canonical forms $(a b_1 a^{-1}, \dots, a b_s a^{-1}) \in G^s$. Bob sends the $r$-tuple of canonical forms $(b a_1 b^{-1}, \dots, b a_r b^{-1}) \in G^r$.
3. **Key derivation:** Using her secret word for $a$, Alice multiplies Bob's conjugates to obtain $b a b^{-1} = \prod_{t=1}^L (b a_{i_t} b^{-1})^{\varepsilon_t}$ and computes $K_A = a (b a b^{-1})^{-1} = a b a^{-1} b^{-1}$. Bob symmetrically computes $a b a^{-1} = \prod_{t=1}^M (a b_{j_t} a^{-1})^{\delta_t}$ and forms $K_B = (a b a^{-1}) b^{-1} = a b a^{-1} b^{-1}$.

## Depends on

- [Simultaneous Conjugacy Search Problem](simultaneous-conjugacy-search-problem.md)
- [Non-abelian Diffie–Hellman conjugacy and decomposition problems](non-abelian-dh-and-decomposition-problems.md)

## Proof depends on

None.

## Sources

- I. Anshel, M. Anshel, and D. Goldfeld, "An Algebraic Method for Public-Key Cryptography", *Mathematical Research Letters* 6(3), 1999, Section 2 ([DOI 10.4310/MRL.1999.v6.n3.a3](https://doi.org/10.4310/MRL.1999.v6.n3.a3)).
- A. Myasnikov, V. Shpilrain, and A. Ushakov, *Non-commutative Cryptography and Complexity of Group-theoretic Problems*, Mathematical Surveys and Monographs 177, American Mathematical Society, 2011, Section 4.5 ([DOI 10.1090/surv/177](https://doi.org/10.1090/surv/177)).
