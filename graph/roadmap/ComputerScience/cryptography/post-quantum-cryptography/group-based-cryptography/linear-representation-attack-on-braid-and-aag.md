# Representation-theoretic linearization attacks on braid protocols

A linear representation $\rho : B_n \to \mathrm{GL}_D(F)$ turns braid conjugacy into linear equations $\rho(y) X = X \rho(x)$, giving the expected polynomial-time key recoveries of Cheon–Jun (2003) for Ko–Lee and Tsaban (2015) for Anshel–Anshel–Goldfeld, which Tsaban (2015, §1) calls "impractical for standard values of $N$ (e.g., $N = 100$)" ($N$ the braid index).

Let $F$ be a field and let $\rho : B_n \to \mathrm{GL}_D(F)$ be a polynomial-time computable linear representation of the braid group $B_n$ (in particular, a faithful specialization of the Lawrence–Krammer representation of dimension $D = \binom{n}{2}$ admitting polynomial-time inversion back to canonical braid normal form).

**Theorem (Cheon–Jun, 2003; Tsaban, 2015).**

1. **Ko–Lee key recovery via Lawrence–Krammer linearization (Cheon–Jun, 2003):** In the Ko–Lee protocol on $B_{2m}$ with transcript $(x, y_A = a x a^{-1}, y_B = b x b^{-1})$ ($a \in LB_m, b \in RB_m$), let $V_L = \operatorname{span}_F(\rho(LB_m)) \subseteq M_D(F)$ be the linear subspace spanned by $\rho(LB_m)$, which commutes elementwise with $\rho(RB_m)$. The secret matrix $\rho(a)$ lies in the solution space of the homogeneous linear system

$$
X \in V_L, \qquad X \rho(x) = \rho(y_A) X.
$$

Any invertible solution $X \in V_L$ satisfies $X \rho(y_B) X^{-1} = \rho(b y_A b^{-1}) = \rho(K)$. When $\rho$ is a faithful, polynomial-time invertible specialization of the Lawrence–Krammer representation, inverting $\rho$ recovers the exact shared braid $K \in B_{2m}$.

2. **AAG key recovery via linear-span membership (Tsaban, 2015):** In the AAG protocol with generating tuples $\bar{a}, \bar{b}$ and left-conjugated messages $a \bar{b} a^{-1}, b \bar{a} b^{-1}$, solve the simultaneous linear system $X \rho(b_j) = \rho(a b_j a^{-1}) X$ ($1 \le j \le s$) for an invertible $X$ inside the subalgebra $\mathcal{A} = \operatorname{span}_F(\rho(A)) \subseteq M_D(F)$ (which is determined up to an invertible element of $C_{\mathcal{A}}(\rho(B))$). Expressing $X = \sum_{w} c_w \rho(w)$ as an $F$-linear combination of words $w$ in $\bar{a}^{\pm 1}$ and applying the inner automorphism $\rho(b) (\cdot) \rho(b)^{-1}$ termwise via Bob's message $\rho(b \bar{a} b^{-1})$ yields $\rho(b) X \rho(b)^{-1}$, from which the adversary recovers the exact image of the shared commutator

$$
\rho(K) = X \bigl(\rho(b) X \rho(b)^{-1}\bigr)^{-1} = \rho(a b a^{-1} b^{-1}).
$$

## Depends on

- [Correctness and CSP reduction of the Ko–Lee braid protocol](ko-lee-correctness-and-csp-reduction.md)
- [Correctness and SCSP reduction of Anshel–Anshel–Goldfeld key exchange](aag-correctness-and-scsp-reduction.md)
- [Lawrence Krammer Rep](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/artin-groups/lawrence-krammer/the-lawrence-krammer-representation/lawrence-krammer-rep.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [Correctness and CSP reduction of the Ko–Lee braid protocol](ko-lee-correctness-and-csp-reduction.md)
- [Correctness and SCSP reduction of Anshel–Anshel–Goldfeld key exchange](aag-correctness-and-scsp-reduction.md)
- [Lawrence Krammer Rep](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/artin-groups/lawrence-krammer/the-lawrence-krammer-representation/lawrence-krammer-rep.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- J. H. Cheon and B. Jun, "A Polynomial Time Algorithm for the Braid Diffie–Hellman Conjugacy Problem", *CRYPTO 2003*, LNCS 2729, Springer, 2003, Sections 3–4 ([DOI 10.1007/978-3-540-45146-4_13](https://doi.org/10.1007/978-3-540-45146-4_13)).
- B. Tsaban, "Polynomial-Time Solutions of Computational Problems in Noncommutative-Algebraic Cryptography", *Journal of Cryptology* 28(3), 2015, Sections 1, 5, 6, and 8 ([DOI 10.1007/s00145-013-9170-9](https://doi.org/10.1007/s00145-013-9170-9); [arXiv:1210.8114v3](https://arxiv.org/abs/1210.8114v3)).
