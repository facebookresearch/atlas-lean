# Galois symbol (norm-residue homomorphism) $K_n^M(F)/m \to H^n(G_F, \mu_m^{\otimes n})$

For a field $F$ and integer $m \ge 1$ invertible in $F$, the Kummer boundary map and cup product induce the well-defined Galois symbol homomorphism $h_{F, m}^n : K_n^M(F)/m K_n^M(F) \to H^n(G_F, \mu_m^{\otimes n})$.

Let $F$ be a field with separable closure $F_s$ and absolute Galois group $G_F = \operatorname{Gal}(F_s / F)$, and let $m \ge 1$ be an integer not divisible by $\operatorname{char}(F)$. Let $\mu_m \subset F_s^\times$ be the discrete $G_F$-module of $m$-th roots of unity, and let $\mu_m^{\otimes n}$ be its $n$-fold tensor power over $\mathbb{Z}/m\mathbb{Z}$ (with $\mu_m^{\otimes 0} = \mathbb{Z}/m\mathbb{Z}$).

From the Kummer exact sequence $1 \to \mu_m \to F_s^\times \xrightarrow{(\cdot)^m} F_s^\times \to 1$ and Hilbert's Theorem 90 ($H^1(G_F, F_s^\times) = 0$), the connecting homomorphism yields an isomorphism $\delta_m : F^\times / (F^\times)^m \xrightarrow{\sim} H^1(G_F, \mu_m)$. Because the cup product satisfies the Steinberg vanishing $\delta_m(a) \cup \delta_m(1 - a) = 0$ in $H^2(G_F, \mu_m^{\otimes 2})$ for all $a \in F \setminus \{0, 1\}$ (by norm compatibility in cyclic Kummer extensions), taking $n$-fold cup products descends to a canonical graded ring homomorphism, the **Galois symbol** (or **norm-residue homomorphism**):

$$h_{F, m}^n : K_n^M(F) / m K_n^M(F) \longrightarrow H^n(G_F, \mu_m^{\otimes n}), \qquad \{a_1, \dots, a_n\} \longmapsto \delta_m(a_1) \cup \cdots \cup \delta_m(a_n).$$

## Depends on

- [Milnor $K$-groups of a field](milnor-k-groups-of-a-field.md)
- [Kummer theory for abelian extensions of exponent dividing n](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/kummer-theory.md)
- [Hilbert's Theorem 90 for Galois extensions](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/hilbert-s-theorem-90-for-galois-extensions.md)
- [Kummer homomorphism](../../../RepresentationTheory/group-cohomology/kummer-classes-in-first-galois-cohomology/kummer-hom.md)

## Proof depends on

- [Steinberg symbol identities and graded-commutativity of $K_*^M(F)$](steinberg-symbol-identities-in-milnor-k-theory.md)
- [Hilbert's Theorem 90 for Galois extensions](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/hilbert-s-theorem-90-for-galois-extensions.md)

## Sources

- Philippe Gille and Tamás Szamuely, *Central Simple Algebras and Galois Cohomology*, 2nd ed., Cambridge Studies in Advanced Mathematics 165, Cambridge University Press, 2017 ([doi:10.1017/9781316661277](https://doi.org/10.1017/9781316661277)), Section 4.6 (Proposition 4.6.1 and Corollary 4.6.2) and Section 7.5, pp. 122–125 and 236–238.
