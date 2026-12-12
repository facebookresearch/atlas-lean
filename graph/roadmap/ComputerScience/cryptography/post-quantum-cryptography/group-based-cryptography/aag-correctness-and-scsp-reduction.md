# Correctness and SCSP reduction of Anshel–Anshel–Goldfeld key exchange

In the Anshel–Anshel–Goldfeld protocol with left-conjugated messages, Alice and Bob derive the identical shared commutator $K_A = K_B = a b a^{-1} b^{-1}$, and solving the subgroup-restricted Simultaneous Conjugacy Search Problem recovers the shared key.

Consider an execution of the Anshel–Anshel–Goldfeld protocol over a group $G$ with public generator tuples $\bar{a} = (a_1, \dots, a_r)$, $\bar{b} = (b_1, \dots, b_s)$, left-conjugated messages $a \bar{b} a^{-1}$ and $b \bar{a} b^{-1}$, and private words $a \in A = \langle \bar{a} \rangle$ and $b \in B = \langle \bar{b} \rangle$.

**Theorem (Anshel–Anshel–Goldfeld, 1999).**

1. **Exact algebraic correctness:** Because left conjugation $x \mapsto g x g^{-1}$ is a group automorphism of $G$, the word products evaluate to

$$
\prod_{t=1}^L (b a_{i_t} b^{-1})^{\varepsilon_t} = b a b^{-1}, \qquad \prod_{t=1}^M (a b_{j_t} a^{-1})^{\delta_t} = a b a^{-1}.
$$

Consequently, Alice's derived key $K_A = a (b a b^{-1})^{-1}$ and Bob's derived key $K_B = (a b a^{-1}) b^{-1}$ are identically equal in $G$:

$$
K_A = a (b a b^{-1})^{-1} = a b a^{-1} b^{-1} = (a b a^{-1}) b^{-1} = K_B.
$$

2. **Reduction to subgroup-restricted SCSP:** Suppose an adversary finds any element $a' \in A$ (expressed as a word in $\bar{a}^{\pm 1}$) satisfying $a' b_j (a')^{-1} = a b_j a^{-1}$ for every $1 \le j \le s$ (solving $s$-$\mathrm{SCSP}(G, A)$ on $(\bar{b}, a \bar{b} a^{-1})$). Then $a^{-1} a' \in C_G(B)$, so $a' b (a')^{-1} = a b a^{-1}$. Evaluating the word for $a'$ on Bob's message $b \bar{a} b^{-1}$ yields $b a' b^{-1}$, and computing $a' (b a' b^{-1})^{-1} = a' b (a')^{-1} b^{-1} = a b a^{-1} b^{-1} = K_B$ recovers the exact shared key.

## Depends on

- [Anshel–Anshel–Goldfeld commutator key-exchange protocol](anshel-anshel-goldfeld-commutator-key-exchange.md)
- [Simultaneous Conjugacy Search Problem](simultaneous-conjugacy-search-problem.md)

## Proof depends on

- [Anshel–Anshel–Goldfeld commutator key-exchange protocol](anshel-anshel-goldfeld-commutator-key-exchange.md)
- [Simultaneous Conjugacy Search Problem](simultaneous-conjugacy-search-problem.md)

## Sources

- I. Anshel, M. Anshel, and D. Goldfeld, "An Algebraic Method for Public-Key Cryptography", *Mathematical Research Letters* 6(3), 1999, Section 2 ([DOI 10.4310/MRL.1999.v6.n3.a3](https://doi.org/10.4310/MRL.1999.v6.n3.a3)).
- A. Myasnikov, V. Shpilrain, and A. Ushakov, *Non-commutative Cryptography and Complexity of Group-theoretic Problems*, Mathematical Surveys and Monographs 177, American Mathematical Society, 2011, Section 4.5 ([DOI 10.1090/surv/177](https://doi.org/10.1090/surv/177)).
