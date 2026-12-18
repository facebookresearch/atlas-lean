# Schubert Classification of 2-Bridge Knots and Links

Two-bridge links $b(p,q)$ and $b(p',q')$ are isotopic exactly when $p = p'$ and $q' \equiv q^{\pm 1} \pmod p$; consequently $b(p,q)$ is amphicheiral exactly when $q^2 \equiv -1 \pmod p$.

For integers $p \ge 1$ and $q$ with $\gcd(p,q) = 1$, let $b(p,q) \subset S^3$ be the two-bridge link in Schubert normal form, which is the numerator closure of the rational tangle of fraction $p/q$ described in [Conway Classification of Rational Tangles](conway-rational-tangle-classification.md). It depends only on $q \bmod p$ (and, for $p = 1$, is the unknot). It is a knot when $p$ is odd and a two-component link when $p$ is even. Links are considered up to ambient isotopy in $S^3$, equivalently up to orientation-preserving homeomorphism of $S^3$. The mirror image of a link is its image under an orientation-reversing homeomorphism of $S^3$; a link is amphicheiral if it is isotopic to its mirror image as an unoriented link.

**Theorem.** Let $p, p' \ge 1$ and $\gcd(p,q) = \gcd(p',q') = 1$.

(a) The unoriented links $b(p,q)$ and $b(p',q')$ are isotopic if and only if $p = p'$ and either $q' \equiv q \pmod p$ or $q q' \equiv 1 \pmod p$.

(b) The mirror image of $b(p,q)$ is $b(p,-q)$. Hence $b(p,q)$ is amphicheiral if and only if $q^2 \equiv -1 \pmod p$.

(c) For odd $p$, the same criterion classifies two-bridge knots up to isotopy as oriented knots, since every two-bridge knot is invertible; for even $p$, the oriented two-component links $b(p,q)$ and $b(p,q')$ are isotopic if and only if $q' \equiv q^{\pm 1} \pmod{2p}$, where $q, q'$ are taken odd.

For example, the torus link $b(m,1)$ of type $(2,m)$ is chiral for every $m \ge 3$, the figure-eight knot $b(5,2)$ is amphicheiral because $2^2 \equiv -1 \pmod 5$, and the twist knot $5_2 = b(7,2)$ is chiral.

## Context

Most knots and catenanes produced by recombinases and topoisomerases acting on circular DNA, and many synthetic molecular knots, are two-bridge, so this arithmetic criterion decides their isotopy type and chirality directly from a fraction.

## Depends on

- [Conway Classification of Rational Tangles](conway-rational-tangle-classification.md)

## Proof depends on

- [Conway Classification of Rational Tangles](conway-rational-tangle-classification.md)

## Expansion

Part (a) is the closure statement of the rational tangle classification, proved via the double branched cover of $b(p,q)$, which is the lens space $L(p,q)$, together with the Reidemeister-Brody classification $L(p,q) \cong L(p,q')$ by orientation-preserving homeomorphism if and only if $q' \equiv q^{\pm 1} \pmod p$, and the fact that each lens space covers a unique two-bridge link (Hodgson-Rubinstein). Part (b) follows because reflecting the normal form negates every twist and hence the fraction; then $b(p,q) \cong b(p,-q)$ means $-q \equiv q$ or $-q \cdot q \equiv 1 \pmod p$, and the first congruence holds only when $p \le 2$, where $q^2 \equiv -1$ also holds. Part (c) refines Schubert's argument by tracking orientations of the two bridges in the normal form. Prerequisites are the lens space classification, the identification of double branched covers of two-bridge links, the uniqueness of two-bridge links with a given double branched cover, and invertibility of two-bridge knots.

## Sources

- [H. Schubert, Knoten mit zwei Brucken, Mathematische Zeitschrift 65 (1956) 133-170](https://doi.org/10.1007/BF01473875)
