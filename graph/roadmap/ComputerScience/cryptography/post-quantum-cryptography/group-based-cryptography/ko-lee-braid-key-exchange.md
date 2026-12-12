# Ko–Lee braid-group key-exchange protocol

The Ko–Lee protocol exchanges a shared braid in the Artin braid group $B_{2m}$ by having Alice and Bob conjugate a public braid $x \in B_{2m}$ by private elements from the commuting left and right subgroups $LB_m$ and $RB_m$.

Fix an integer $m \ge 2$ and consider the Artin braid group $B_{2m}$ on $2m$ strands with standard generators $\sigma_1, \dots, \sigma_{2m - 1}$. Define the left and right commuting subgroups

$$
LB_m = \langle \sigma_1, \dots, \sigma_{m - 1} \rangle \le B_{2m}, \qquad RB_m = \langle \sigma_{m + 1}, \dots, \sigma_{2m - 1} \rangle \le B_{2m}.
$$

Because every generator index $i \le m - 1$ of $LB_m$ and every generator index $j \ge m + 1$ of $RB_m$ satisfy $|i - j| \ge 2$, the far-commutativity relations $\sigma_i \sigma_j = \sigma_j \sigma_i$ force $a b = b a$ for all $a \in LB_m$ and $b \in RB_m$.

Given a public base braid $x \in B_{2m}$ (represented in left-canonical Garside normal form):

1. Alice samples a secret $a \in LB_m$ and sends the canonical form of $y_A = a x a^{-1}$.
2. Bob samples a secret $b \in RB_m$ and sends the canonical form of $y_B = b x b^{-1}$.
3. Alice computes $K_A = a y_B a^{-1}$ and Bob computes $K_B = b y_A b^{-1}$, converting the resulting braid to its unique left-canonical normal form to derive a shared key.

## Depends on

- [Braid group on n strands](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/endomorphisms-of-braid-groups/braid-group.md)
- [Non-abelian Diffie–Hellman conjugacy and decomposition problems](non-abelian-dh-and-decomposition-problems.md)

## Proof depends on

None.

## Sources

- K. H. Ko, S. J. Lee, J. H. Cheon, J. W. Han, J. Kang, and C. Park, "New Public-Key Cryptosystem Using Braid Groups", *CRYPTO 2000*, LNCS 1880, Springer, 2000, Section 3 ([DOI 10.1007/3-540-44598-6_10](https://doi.org/10.1007/3-540-44598-6_10)).
