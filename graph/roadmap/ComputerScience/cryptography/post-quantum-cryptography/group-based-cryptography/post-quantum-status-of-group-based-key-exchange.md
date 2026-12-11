# Cryptanalytic boundaries of non-commutative group-based post-quantum cryptography

This node covers the cryptanalysis of the group-based key-exchange schemes on the pages under Depends on, as reported by Tsaban (2015), Shpilrain (2008), Kotov and Ushakov (2015), and Garber, Kahrobaei, and Lam (2015).

Tsaban (2015, abstract) gives "a provable polynomial time solution of the Commutator Key Exchange Problem, the computational problem on which, in the passive adversary model, the security of the Anshel–Anshel–Goldfeld 1999 Commutator key exchange protocol is based", and stresses that his cryptanalyses, "like the Cheon–Jun cryptanalysis, while of expected polynomial time, are impractical for standard values of $N$ (e.g., $N = 100$)" (§1). Shpilrain (2008, abstract) shows that Stickel's choice of platform "makes the scheme vulnerable to linear algebra attacks with very high success rate in recovering the shared secret key (100% in our experiments)". Kotov and Ushakov (2015, abstract) show for certain polycyclic groups that "despite low success of the length based attack shown in [5] the protocol can be broken by a deterministic polynomial-time algorithm", where [5] is Garber–Kahrobaei–Lam (2015).

## Expansion

Decompose into (i) formal separation between worst-case undecidability of group-theoretic decision problems and average-case cryptographic one-wayness, (ii) classification of faithful linear representation degrees for Artin, polycyclic, and nonlinear (e.g., Thompson's $F$ or non-residually-finite) groups, (iii) precise quantum query and circuit bounds for non-abelian hidden-subgroup and hidden-shift problems relevant to group-based key exchange, and (iv) formal analysis of semidirect-product key-exchange proposals against Shpilrain-type linearization.

## Depends on

- [Shpilrain's linear-algebra attack on Stickel's protocol](shpilrain-linear-algebra-attack-on-stickel.md)
- [Garside super and ultra summit set attacks on braid CSP](garside-summit-set-attack-on-braid-csp.md)
- [Length-based attack analysis via generic free subgroups](length-based-attack-success-on-random-braids.md)
- [Representation-theoretic linearization attacks on braid protocols](linear-representation-attack-on-braid-and-aag.md)
- [Structural and length-based cryptanalysis of polycyclic and metabelian schemes](metabelian-and-polycyclic-cryptanalysis.md)

## Proof depends on

- [Shpilrain's linear-algebra attack on Stickel's protocol](shpilrain-linear-algebra-attack-on-stickel.md)
- [Garside super and ultra summit set attacks on braid CSP](garside-summit-set-attack-on-braid-csp.md)
- [Length-based attack analysis via generic free subgroups](length-based-attack-success-on-random-braids.md)
- [Representation-theoretic linearization attacks on braid protocols](linear-representation-attack-on-braid-and-aag.md)
- [Structural and length-based cryptanalysis of polycyclic and metabelian schemes](metabelian-and-polycyclic-cryptanalysis.md)

## Sources

- A. Myasnikov, V. Shpilrain, and A. Ushakov, *Non-commutative Cryptography and Complexity of Group-theoretic Problems*, Mathematical Surveys and Monographs 177, American Mathematical Society, 2011, Chapters 4–6 ([DOI 10.1090/surv/177](https://doi.org/10.1090/surv/177)).
- B. Tsaban, "Polynomial-Time Solutions of Computational Problems in Noncommutative-Algebraic Cryptography", *Journal of Cryptology* 28(3), 2015, abstract and Sections 1 and 5 ([DOI 10.1007/s00145-013-9170-9](https://doi.org/10.1007/s00145-013-9170-9); [arXiv:1210.8114v3](https://arxiv.org/abs/1210.8114v3)).
- V. Shpilrain, "Cryptanalysis of Stickel's Key Exchange Scheme", *Computer Science – Theory and Applications (CSR 2008)*, LNCS 5010, Springer, 2008, abstract and Sections 3–4 ([DOI 10.1007/978-3-540-79709-8_29](https://doi.org/10.1007/978-3-540-79709-8_29)).
- M. Kotov and A. Ushakov, "Analysis of a certain polycyclic-group-based cryptosystem", *Journal of Mathematical Cryptology* 9(3), 2015, abstract and Sections 3–4 ([DOI 10.1515/jmc-2015-0013](https://doi.org/10.1515/jmc-2015-0013)).
- J. Gryak and D. Kahrobaei, "The status of polycyclic group-based cryptography: A survey and open problems", *Groups Complexity Cryptology* 8(2), 2016, Sections 5–6 ([DOI 10.1515/gcc-2016-0013](https://doi.org/10.1515/gcc-2016-0013)).
