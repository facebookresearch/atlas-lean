# Relativized separation of the bounded arithmetic hierarchy

When relativized by a fresh unary predicate symbol $\alpha$, Buss's bounded arithmetic hierarchy is strictly ascending: $S^i_2(\alpha) \subsetneq T^i_2(\alpha) \subsetneq S^{i+1}_2(\alpha)$ for every integer $i \ge 1$, so $S_2(\alpha)$ is not finitely axiomatizable.

Extend Buss's language $L_2$ with a new uninterpreted unary predicate symbol $\alpha$, and let $S^i_2(\alpha)$ and $T^i_2(\alpha)$ denote the relativized theories with $\Sigma^b_i(\alpha)\text{-}\mathrm{PIND}$ and $\Sigma^b_i(\alpha)\text{-}\mathrm{IND}$ respectively, with $S_2(\alpha) = \bigcup_{i \ge 1} S^i_2(\alpha)$.

**Theorem (Krajíček–Pudlák–Takeuti; Buss–Krajíček).**

1. For every integer $i \ge 1$, $S^i_2(\alpha) \subsetneq T^i_2(\alpha)$: in fact, $T^i_2(\alpha)$ is not even $\forall \Sigma^b_i(\alpha)$-conservative over $S^i_2(\alpha)$, separated by relativized $\mathrm{PLS}^{\Sigma^p_{i-1}}$ search problems (Buss–Krajíček 1994).
2. For every integer $i \ge 1$, $T^i_2(\alpha) \subsetneq S^{i+1}_2(\alpha)$ (Krajíček–Pudlák–Takeuti 1991, combining the relativized KPT collapse theorem with the Yao–Håstad oracle separation of the polynomial hierarchy).
3. Consequently, the relativized theory $S_2(\alpha)$ is not finitely axiomatizable.

**Proof sketch.** For $S^i_2(\alpha) \subsetneq T^i_2(\alpha)$, Buss and Krajíček construct an oracle $\mathrm{PLS}^{\Sigma^p_{i-1}}$ problem whose local optimum cannot be found by any polynomial-time $\Sigma^p_{i-1}$-oracle machine making polynomially bounded queries, separating $T^i_2(\alpha)$ from $S^i_2(\alpha)$ via witnessing. For $T^i_2(\alpha) \subsetneq S^{i+1}_2(\alpha)$, the relativized Krajíček–Pudlák–Takeuti collapse theorem shows that $T^i_2(\alpha) = S^{i+1}_2(\alpha)$ would collapse the relativized polynomial hierarchy $\mathrm{PH}^A$ for every oracle $A$, contradicting Yao's (1985) and Håstad's (1986) theorem that there exists an oracle $A$ separating every level of $\mathrm{PH}^A$.

## Depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)
- [Buss–Krajíček PLS witnessing theorem for T^1_2](pls-witnessing-for-t21.md)
- [Krajíček–Pudlák–Takeuti collapse theorem](krajicek-pudlak-takeuti-collapse-theorem.md)

## Proof depends on

- [Buss–Krajíček PLS witnessing theorem for T^1_2](pls-witnessing-for-t21.md)
- [Krajíček–Pudlák–Takeuti collapse theorem](krajicek-pudlak-takeuti-collapse-theorem.md)

## Sources

- S. R. Buss and J. Krajíček, "An application of Boolean complexity to separation problems in bounded arithmetic", *Proceedings of the London Mathematical Society* (3) 69(1):1–21, 1994, [doi:10.1112/plms/s3-69.1.1](https://doi.org/10.1112/plms/s3-69.1.1) (Theorem 5: $S^i_2(\alpha) \subsetneq T^i_2(\alpha)$).
- J. Krajíček, P. Pudlák, and G. Takeuti, "Bounded arithmetic and the polynomial hierarchy", *Annals of Pure and Applied Logic* 52(1–2):143–153, 1991, [doi:10.1016/0168-0072(91)90043-L](https://doi.org/10.1016/0168-0072(91)90043-L) (Section 3: $T^i_2(\alpha) \subsetneq S^{i+1}_2(\alpha)$ and non-finite-axiomatizability of $S_2(\alpha)$).
- A. C.-C. Yao, "Separating the polynomial-time hierarchy by oracles", in *FOCS 1985*, IEEE, 1985, pp. 1–10, [doi:10.1109/SFCS.1985.49](https://doi.org/10.1109/SFCS.1985.49), and J. Håstad, "Almost optimal lower bounds for small depth circuits", in *STOC 1986*, ACM, 1986, pp. 6–20, [doi:10.1145/12130.12132](https://doi.org/10.1145/12130.12132) (oracle separation of $\mathrm{PH}$).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Chapter 10, Section 10.4).
