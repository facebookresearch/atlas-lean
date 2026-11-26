# Reduced-trace sets over $\mathbb{Q}_p$

Let $a, b \in \mathbb{Q}^\times$ and let $p$ be a prime. Let
$\operatorname{red}_p \colon \mathbb{Z}_p \to \mathbb{F}_p$ be the reduction map, and let
$U_p \subseteq \mathbb{F}_p$ be the set of $s$ such that $x^2 - sx + 1$ is irreducible in
$\mathbb{F}_p[x]$.

1. If $p \notin \Delta_{a,b}$, then $S_{a,b}(\mathbb{Q}_p) = \mathbb{Q}_p$.
2. If $p \in \Delta_{a,b}$, then
   $\operatorname{red}_p^{-1}(U_p) \subseteq S_{a,b}(\mathbb{Q}_p) \subseteq \mathbb{Z}_p$.

This is Poonen's Lemma 2.1. His proof: $s \in S_{a,b}(\mathbb{Q}_p)$ if and only if $x^2 - sx + 1$
is the reduced characteristic polynomial of an element of $H_{a,b} \otimes \mathbb{Q}_p$. If
$p \notin \Delta_{a,b}$, then $H_{a,b} \otimes \mathbb{Q}_p \cong M_2(\mathbb{Q}_p)$, and every monic
quadratic polynomial is a characteristic polynomial. If $p \in \Delta_{a,b}$, then
$H_{a,b} \otimes \mathbb{Q}_p$ is the ramified quaternion algebra over $\mathbb{Q}_p$, and
$x^2 - sx + 1$ is a reduced characteristic polynomial if and only if it is a power of a monic
irreducible polynomial in $\mathbb{Q}_p[x]$. If $\operatorname{red}_p(s) \in U_p$, then
$x^2 - sx + 1$ is irreducible over $\mathbb{Q}_p$; if $s \in \mathbb{Q}_p \setminus \mathbb{Z}_p$,
then $x^2 - sx + 1$ is a product of two distinct factors, by the theory of Newton polygons.

## Expansion

This node is still to be broken down. A good expansion states and links each assertion of the
proof above:

- $s \in S_{a,b}(\mathbb{Q}_p)$ exactly when $x^2 - sx + 1$ is the reduced characteristic polynomial of
  an element of $H_{a,b} \otimes \mathbb{Q}_p$;
- every monic quadratic polynomial over $\mathbb{Q}_p$ is the characteristic polynomial of an element
  of $M_2(\mathbb{Q}_p)$;
- for $p \in \Delta_{a,b}$ the reduced characteristic polynomials of $H_{a,b} \otimes \mathbb{Q}_p$ are
  the powers of monic irreducible polynomials in $\mathbb{Q}_p[x]$;
- $\operatorname{red}_p(s) \in U_p$ makes $x^2 - sx + 1$ irreducible over $\mathbb{Q}_p$;
- for $s \notin \mathbb{Z}_p$, $x^2 - sx + 1$ is a product of two distinct factors, by the theory of
  Newton polygons.

Each page states its result precisely, with its locator in a source it cites.

## Depends on

- [The reduced-trace sets $S_{a,b}$](reduced-trace-sets.md)
- [The ramified primes of the quaternion algebra $H_{a,b}$](../../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/quaternion-algebra-ramified-primes.md), for $\Delta_{a,b}$
- [The set $U_q$ of traces of irreducible quadratics $x^2 - sx + 1$](../../../../FieldTheory/finite-fields/traces-of-irreducible-quadratics.md)
- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers.md)

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682; author's version with the corrections of
  April 15, 2019 to the proof of Lemma 2.3, <https://math.mit.edu/~poonen/papers/ae.pdf>: Lemma 2.1
  and its proof, pp. 2–3.
