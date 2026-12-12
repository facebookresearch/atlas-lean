# Length-based attack on non-commutative conjugacy search

A length-based attack (LBA) attempts to peel off the factors of a secret conjugator $s = h_{i_1}^{\varepsilon_1} \cdots h_{i_L}^{\varepsilon_L} \in H$ from a simultaneous conjugate tuple $\bar{y} = s \bar{x} s^{-1}$ by memory-bounded descent on a group length function $L$.

Let $G$ be a finitely generated non-abelian group equipped with an efficiently computable length function $L : G \to \mathbb{R}_{\ge 0}$ (such as freely reduced word length, Garside canonical length, Dehornoy handle-reduction length, or polycyclic exponent norm), extended to $k$-tuples by $L(z_1, \dots, z_k) = \sum_{j=1}^k L(z_j)$. Let $H = \langle h_1, \dots, h_r \rangle \le G$ be a public subgroup, and let $(\bar{x}, \bar{y})$ be a $k$-SCSP instance with $\bar{y} = s \bar{x} s^{-1}$ for $s \in H$.

The *memory length-based attack* (Memory-LBA) with memory size $M \ge 1$, as Garber, Kahrobaei and Lam describe it (2015, §4.1.3): allocate an array $S$ of size $M$, initialized with $\bar{y}$ and the conjugator $1$. In every round, every tuple $\bar{z} = w^{-1} \bar{y} w$ in $S$ is removed and conjugated by every generator literal $g \in \{h_1^{\pm 1}, \dots, h_r^{\pm 1}\}$; if some $g^{-1} \bar{z} g$ equals $\bar{x}$, the attack outputs $w g$, which satisfies $(w g) \bar{x} (w g)^{-1} = \bar{y}$; otherwise only the $M$ conjugated tuples of smallest length $L$ are inserted back into $S$. The attack halts at a predefined time-out.

Hughes and Tannenbaum (2002) suggested the length-based approach; Garber, Kahrobaei and Lam (2015, §4.1.3) credit the memory variant to Garber, Kaplan, Teicher, Tsaban and Vishne (2005).

## Depends on

- [Simultaneous Conjugacy Search Problem](simultaneous-conjugacy-search-problem.md)
- [Anshel–Anshel–Goldfeld commutator key-exchange protocol](anshel-anshel-goldfeld-commutator-key-exchange.md)

## Proof depends on

None.

## Sources

- D. Garber, D. Kahrobaei, and H. T. Lam, "Length-based attacks in polycyclic groups", *Journal of Mathematical Cryptology* 9(1), 2015, Section 4.1.3 ([DOI 10.1515/jmc-2014-0003](https://doi.org/10.1515/jmc-2014-0003); [arXiv:1305.0548v2](https://arxiv.org/abs/1305.0548v2)).
- D. Garber, S. Kaplan, M. Teicher, B. Tsaban, and U. Vishne, "Probabilistic solutions of equations in the braid group", *Advances in Applied Mathematics* 35(3), 2005, pp. 323–334 ([DOI 10.1016/j.aam.2005.03.002](https://doi.org/10.1016/j.aam.2005.03.002); [arXiv:math/0404076](https://arxiv.org/abs/math/0404076)).
- J. Hughes and A. Tannenbaum, "Length-Based Attacks for Certain Group Based Encryption Rewriting Systems", *Workshop SECI 2002*, 2002 ([arXiv:cs/0306032](https://arxiv.org/abs/cs/0306032)).
- D. Garber, S. Kaplan, M. Teicher, B. Tsaban, and U. Vishne, "Length-based conjugacy search in the braid group", *Contemporary Mathematics* 418, American Mathematical Society, 2006, Sections 1–4 ([DOI 10.1090/conm/418/07947](https://doi.org/10.1090/conm/418/07947); [arXiv:math/0209267v5](https://arxiv.org/abs/math/0209267v5)).
- A. G. Myasnikov and A. Ushakov, "Random subgroups and analysis of the length-based and quotient attacks", *Journal of Mathematical Cryptology* 2(1), 2008, Sections 2–4 ([DOI 10.1515/JMC.2008.003](https://doi.org/10.1515/JMC.2008.003)).
- A. Myasnikov, V. Shpilrain, and A. Ushakov, *Group-based Cryptography*, Birkhäuser, 2008, Chapter 11 ([DOI 10.1007/978-3-7643-8827-0_11](https://doi.org/10.1007/978-3-7643-8827-0_11)).
