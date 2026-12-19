# Milnor Triple Linking Number Detects Borromean Rings

For three-component links with vanishing pairwise linking numbers, Milnor's triple linking number is an integer link-homotopy invariant; it equals $\pm 1$ for the Borromean rings and $0$ for the trivial link, so the Borromean rings are genuinely linked.

Let $L = L_1 \cup L_2 \cup L_3 \subset S^3$ be a tame ordered oriented link with three components, and let $\mathrm{lk}(L_i, L_j)$ denote pairwise linking numbers. Let $G = \pi_1(S^3 \setminus L)$, let $x_1, x_2, x_3 \in G$ be meridians, and let $\lambda_3 \in G$ be a longitude of $L_3$ with $\mathrm{lk}(\lambda_3, L_3) = 0$. By Milnor's theorem, for any fixed $q \ge 3$, modulo the term $G_q$ of the lower central series, $\lambda_3$ is represented by a word $w$ in $x_1, x_2, x_3$. Let $M$ be the Magnus expansion from the free group on $x_1, x_2, x_3$ into the ring of formal power series $\mathbb{Z}\langle\langle X_1, X_2, X_3 \rangle\rangle$ in non-commuting variables, determined by $M(x_i) = 1 + X_i$ and $M(x_i^{-1}) = 1 - X_i + X_i^2 - \cdots$. Define $\mu(123)$ as the coefficient of $X_1 X_2$ in $M(w)$, and $\bar\mu(123)$ as its residue modulo $\Delta = \gcd\big(\mathrm{lk}(L_1,L_2), \mathrm{lk}(L_1,L_3), \mathrm{lk}(L_2,L_3)\big)$.

**Theorem.** Assume $\mathrm{lk}(L_i, L_j) = 0$ for all $i \ne j$. Then

(a) $\bar\mu(123) = \mu(123) \in \mathbb{Z}$ is independent of the choices of meridians, longitude and word, and is invariant under isotopy and under link homotopy (deformations in which distinct components stay disjoint but each component may cross itself);

(b) for the trivial three-component link $\bar\mu(123) = 0$, and for the Borromean rings, with any orientations and ordering, $\bar\mu(123) = \pm 1$.

Consequently the Borromean rings are not link-homotopic, and in particular not isotopic, to the trivial link, although each of their two-component sublinks is trivial.

## Context

Molecular Borromean rings, synthesized by metal-templated self-assembly, are the standard example of a topological bond that is invisible to every pair of components. The triple linking number certifies this genuinely three-body entanglement.

## Depends on

None.

## Proof depends on

None.

## Expansion

Well-definedness uses Milnor's presentation of the nilpotent quotient $G/G_q$ with generators $x_i$ and relations $[x_i, \lambda_i]$ together with $G_q$, and the fact that changing meridians by conjugation or longitudes by their own meridian alters $\mu(123)$ only by multiples of the pairwise linking numbers, which vanish. Link-homotopy invariance follows from the observation that a self-crossing change of one component modifies the link group quotient by commutators that do not affect Magnus coefficients with distinct indices. For the trivial link the longitudes are trivial, and for the Borromean rings the longitude of $L_3$ is the commutator $[x_1, x_2]^{\pm 1}$, whose Magnus expansion is $1 \pm (X_1 X_2 - X_2 X_1) + \cdots$. Prerequisites are the Wirtinger presentation, Milnor's theorem on nilpotent quotients of link groups, the Magnus expansion and its behavior on commutators, and the invariance analysis under self-crossing changes.

## Sources

- [J. Milnor, Link groups, Annals of Mathematics 59 (1954) 177-195](https://doi.org/10.2307/1969685)
