# The graded residue auxiliary ring

For a residue field $\kappa$, let $A=K_*^{MW}(\kappa)[T;\alpha]/(T^2-TB)$ with $\deg T=1$, $B=[-1]$, and $\alpha(a)=\epsilon^{\deg a}a$ for homogeneous $a$. The skew polynomial law is $Ta=\alpha(a)T$. The quotient has the unique left-$T$ normal form $a_0+Ta_1$.

## Construction

The square-class and commutation identities make $\alpha$ an involutive graded automorphism, with $\alpha(B)=B$ and $Ba=\alpha(a)B$. Thus $T^2-TB$ is central in the skew polynomial ring. Its monic quadratic relation gives the free rank-two normal form. Multiplication in degree $n$ is $(a_0+Ta_1)(b_0+Tb_1)=a_0b_0+T(\epsilon^n a_0b_1+a_1b_0+Ba_1b_1)$, so associativity follows from the skew-ring quotient.

## Depends on

- [Epsilon commutation in Milnor–Witt K-theory](../symbol-identities/milnor-witt-epsilon-commutation.md)
- [The Milnor–Witt repeated-symbol identity](../symbol-identities/milnor-witt-symbol-square.md)

## Sources

- Bachmann–Calmès–Déglise–Fasel–Østvær, Milnor–Witt Motives, Memoirs of the AMS (2025) — [source edition](https://doi.org/10.1090/memo/1572), Chapter 2, § 1.1 (the residue theorem and the Serre auxiliary ring; see Morel’s Lemma 3.16 in the published book).
- Déglise, Notes on Milnor–Witt K-theory, arXiv:2305.18609v3 — [source edition](https://arxiv.org/abs/2305.18609v3), proof of Theorem 2.5.2 (auxiliary-ring construction of the residue).
