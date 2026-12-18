# Invariance of Writhe for Reduced Alternating Diagrams

Any two connected reduced alternating diagrams of the same oriented link have the same writhe; consequently every reduced alternating diagram of an amphicheiral knot has writhe zero.

A link diagram is a regular projection to $S^2$ of a tame oriented link in $S^3$ with over/under information at its finitely many crossings. It is alternating if crossings alternate between over and under along every component, connected if its projection is connected, and reduced if it has no nugatory crossing. Each crossing of an oriented diagram has a sign $\pm 1$, and the writhe $w(D)$ is the sum of the signs of all crossings of $D$. Links are considered up to ambient isotopy. A knot is amphicheiral if it is isotopic to its mirror image as an unoriented knot.

**Theorem.** (a) If $D_1$ and $D_2$ are connected, reduced, alternating diagrams of the same oriented link $L$, then $w(D_1) = w(D_2)$.

(b) If $K$ is an amphicheiral knot and $D$ is a connected reduced alternating diagram of $K$ with either orientation, then $w(D) = 0$.

## Context

This settles Tait's writhe conjecture and gives a purely diagrammatic chirality test: an alternating molecular knot drawn without nugatory crossings and with nonzero writhe, such as a trefoil with writhe $\pm 3$, is topologically chiral.

## Depends on

None.

## Proof depends on

- [Kauffman-Murasugi-Thistlethwaite Alternating Crossing Number Theorem](murasugi-kauffman-thistlethwaite-crossing.md)

## Expansion

For (a), let $F_L(a, z)$ be the two-variable Kauffman polynomial, obtained from the regular-isotopy invariant $\Lambda_D(a, z)$ of unoriented diagrams by $F_L = a^{-w(D)} \Lambda_D$. Thistlethwaite shows that for a connected reduced alternating diagram with $n$ crossings the highest power of $z$ in $\Lambda_D$ is $z^{n-1}$, with coefficient $\alpha (a + a^{-1})$ for a positive integer $\alpha$. Hence the $z^{n-1}$ coefficient of $F_L$ is $\alpha a^{-w(D)} (a + a^{-1})$, a Laurent polynomial whose exponents are symmetric about $-w(D)$; since $F_L$ is an invariant of $L$ and $n = c(L)$ is the same for $D_1$ and $D_2$ by the crossing number theorem, $w(D_1) = w(D_2)$. For (b), the mirror diagram $D^*$ is a connected reduced alternating diagram of the mirror knot with $w(D^*) = -w(D)$; amphicheirality and orientation independence of the writhe of a knot diagram then give $w(D) = -w(D)$. Prerequisites are the existence and regular-isotopy invariance of the Kauffman polynomial, the computation of its extreme coefficients for adequate diagrams, the crossing number theorem for alternating links, and the independence of a knot diagram's writhe from the choice of orientation.

## Sources

- [M. B. Thistlethwaite, Kauffman's polynomial and alternating links, Topology 27 (1988) 311-318](https://doi.org/10.1016/0040-9383%2888%2990012-2)
