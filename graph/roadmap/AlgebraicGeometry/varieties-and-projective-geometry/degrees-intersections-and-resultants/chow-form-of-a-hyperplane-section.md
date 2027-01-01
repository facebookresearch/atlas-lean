# Specialization of a Chow form to a hyperplane section

Let $k$ be a field of characteristic zero and let $V \subset \mathbb P^N_k$ be an integral closed subscheme of dimension $r \ge 1$ with [Chow form](chow-form-of-a-projective-variety.md) $F_V(u_0, \dots, u_r)$. Let $h_0 \in k^{N+1}$ be a nonzero vector such that the hyperplane $H_0 = \{ \langle h_0, x \rangle = 0 \}$ does not contain $V$. Let $V_1, \dots, V_s$ be the irreducible components of $V \cap H_0$ with the reduced structure, and let $m_i$ be the length of the local ring of the scheme $V \cap H_0$ at the generic point of $V_i$.

Then every $V_i$ has the dimension $r - 1$, and there is a $c \in k^\times$ with

$$
F_V(h_0, u_1, \dots, u_r) = c \prod_{i=1}^{s} F_{V_i}(u_1, \dots, u_r)^{m_i} .
$$

In particular $\deg V = \sum_i m_i \deg V_i$.

## Depends on

- [Chow form of a projective variety in characteristic zero](chow-form-of-a-projective-variety.md)

## Proof depends on

- [Chow form of a projective variety in characteristic zero](chow-form-of-a-projective-variety.md)
- [Krull's principal ideal theorem for commutative Noetherian rings](../../../RingTheory/local-rings/krull-principal-ideal-theorem.md), for the dimension of the components
- [Cohen–Macaulay local ring](../../../RingTheory/local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md), for the flatness of the family
- [Finite morphisms are the proper locally quasi-finite morphisms](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md), for the finiteness of the family
- [The norm commutes with base change](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/norm-base-change.md), for the specialization of the norm

## Expansion

A good expansion compares the zero sets of both sides, and obtains the exponents from the norm of a finite free algebra that describes the points of $V$ on $r$ hyperplanes, the first of which moves to $H_0$.

## Sources

- J.-B. Bost, H. Gillet and C. Soulé, "Heights of projective varieties and positive Green forms", *J. Amer. Math. Soc.* 7 (1994), 903–1027, <https://doi.org/10.1090/S0894-0347-1994-1260106-X>, §4.3 (not read; unverified), for the theory of Chow forms.

The statement and its proof are derived here.
