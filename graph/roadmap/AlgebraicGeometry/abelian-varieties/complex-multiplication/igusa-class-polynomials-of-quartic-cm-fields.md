# Igusa class polynomials of a primitive quartic CM field

For a primitive quartic CM field $K$, the three Igusa class polynomials $H_{K,1}, H_{K,2}, H_{K,3} \in \mathbb{Q}[X]$ have as roots the absolute Igusa invariants $(j_1(C), j_2(C), j_3(C))$ of genus-$2$ curves $C/\mathbb{C}$ whose Jacobians have complex multiplication by $\mathcal{O}_K$.

Let $K$ be a **primitive quartic CM field**, meaning a quartic CM field containing no imaginary quadratic subfield (so either $K/\mathbb{Q}$ is cyclic of degree $4$ or its Galois closure has group $D_4$). Let $\mathcal{C}(K)$ denote the finite set of $\mathbb{C}$-isomorphism classes of smooth projective genus-$2$ curves $C/\mathbb{C}$ whose Jacobian $\mathrm{Jac}(C)$ has endomorphism ring isomorphic to the maximal order $\mathcal{O}_K$.

For $i \in \{1, 2, 3\}$, the **$i$-th Igusa class polynomial** of $K$ is defined by

$$
H_{K, i}(X) = \prod_{C \in \mathcal{C}(K)} \bigl(X - j_i(C)\bigr) \in \mathbb{Q}[X],
$$

where $(j_1(C), j_2(C), j_3(C))$ are the absolute Igusa invariants of $C$ (assuming $I_2(C) \neq 0$ for all $C \in \mathcal{C}(K)$; alternative invariant triples are used if $I_2 = 0$ occurs).

Unlike Hilbert class polynomials $H_D(X) \in \mathbb{Z}[X]$ in genus $1$, the Igusa class polynomials $H_{K,i}(X)$ generally have nontrivial rational denominators coming from primes $p$ at which a CM genus-$2$ curve reduces to a product of two elliptic curves with the product polarization (superspecial bad reduction).

## Depends on

- [CM field, CM type, and reflex field](cm-type-and-reflex-field.md)
- [Igusa–Clebsch and absolute Igusa invariants of genus-two curves](../../algebraic-curves/hyperelliptic-curves-and-jacobians/igusa-clebsch-and-absolute-igusa-invariants.md)

## Proof depends on

None.

## Sources

- A.-M. Spallek, *Kurven vom Geschlecht 2 und ihre Anwendung in Public-Key-Kryptosystemen*, PhD thesis, Universität Gesamthochschule Essen, 1994.
- A. Weng, "Constructing hyperelliptic curves of genus 2 suitable for cryptography", *Mathematics of Computation* **72** (2003), 435–458, [doi:10.1090/S0025-5718-02-01422-9](https://doi.org/10.1090/S0025-5718-02-01422-9).
- M. Streng, "Computing Igusa class polynomials", *Mathematics of Computation* **83** (2014), 275–309, [doi:10.1090/S0025-5718-2013-02712-3](https://doi.org/10.1090/S0025-5718-2013-02712-3).
