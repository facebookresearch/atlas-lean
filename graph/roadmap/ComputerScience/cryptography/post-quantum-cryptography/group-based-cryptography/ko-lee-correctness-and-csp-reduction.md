# Correctness and CSP reduction of the Ko–Lee braid protocol

In the Ko–Lee protocol, Alice and Bob always agree on the shared braid $a b x b^{-1} a^{-1}$, and passive key recovery is equivalent to $\mathrm{CDH}(B_{2m}, LB_m, RB_m)$ and reduces to subgroup-restricted CSP or DSP in $B_{2m}$.

Let $m \ge 2$ and consider an execution of the Ko–Lee protocol in $B_{2m}$ with public braid $x \in B_{2m}$ and secrets $a \in LB_m$, $b \in RB_m$.

**Theorem (Ko–Lee–Cheon–Han–Kang–Park, 2000; Myasnikov–Shpilrain–Ushakov, 2011).**

1. **Agreement:** The two derived group elements are equal in $B_{2m}$:

$$
K_A = a (b x b^{-1}) a^{-1} = (a b) x (a b)^{-1} = (b a) x (b a)^{-1} = b (a x a^{-1}) b^{-1} = K_B.
$$

Because left-canonical Garside normal form is unique per element of $B_{2m}$, both parties obtain the exact same bit string representation of the shared secret.

2. **Reduction to subgroup-restricted CSP and DSP:** Passive key recovery from the transcript $(x, y_A, y_B)$ is identical to solving $\mathrm{CDH}(B_{2m}, LB_m, RB_m)$. Moreover, if an adversary finds any pair $(a_1, a_2) \in LB_m \times LB_m$ such that $a_1 x a_2 = y_A$ (solving $\mathrm{DSP}(B_{2m}, LB_m, LB_m)$, and in particular if it finds any $a' \in LB_m$ with $a' x (a')^{-1} = y_A$ solving subgroup-restricted CSP), then it recovers the exact shared secret via

$$
a_1 y_B a_2 = a_1 (b x b^{-1}) a_2 = b (a_1 x a_2) b^{-1} = b y_A b^{-1} = K_B.
$$

## Depends on

- [Ko–Lee braid-group key-exchange protocol](ko-lee-braid-key-exchange.md)
- [Non-abelian Diffie–Hellman conjugacy and decomposition problems](non-abelian-dh-and-decomposition-problems.md)
- [Conjugacy Search Problem in a finitely generated group](conjugacy-search-problem.md)

## Proof depends on

- [Ko–Lee braid-group key-exchange protocol](ko-lee-braid-key-exchange.md)
- [Braid group on n strands](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/endomorphisms-of-braid-groups/braid-group.md)
- [Non-abelian Diffie–Hellman conjugacy and decomposition problems](non-abelian-dh-and-decomposition-problems.md)

## Sources

- K. H. Ko, S. J. Lee, J. H. Cheon, J. W. Han, J. Kang, and C. Park, "New Public-Key Cryptosystem Using Braid Groups", *CRYPTO 2000*, LNCS 1880, Springer, 2000, Sections 3.1–3.2 (agreement and CSP reduction) ([DOI 10.1007/3-540-44598-6_10](https://doi.org/10.1007/3-540-44598-6_10)).
- A. Myasnikov, V. Shpilrain, and A. Ushakov, *Non-commutative Cryptography and Complexity of Group-theoretic Problems*, Mathematical Surveys and Monographs 177, American Mathematical Society, 2011, Sections 4.1–4.2 (DSP reduction) ([DOI 10.1090/surv/177](https://doi.org/10.1090/surv/177)).
