# Conway Classification of Rational Tangles

Every rational tangle has a fraction in $\mathbb{Q} \cup \{\infty\}$, and two rational tangles are isotopic relative to their boundary exactly when their fractions coincide; their numerator closures are classified by Schubert's congruence on numerators and denominators.

A tangle is a pair $(B, t)$ of a closed $3$-ball $B$ and two disjoint properly embedded tame arcs $t$ whose four endpoints are fixed points NW, NE, SW, SE of $\partial B$. Two tangles are isotopic rel boundary if there is an ambient isotopy of $B$ fixing $\partial B$ pointwise carrying one onto the other. A tangle is rational if it is obtained from the tangle $[0]$ of two horizontal arcs by a finite sequence of horizontal twists (interchanging NE and SE) and vertical twists (interchanging SW and SE). Each rational tangle is isotopic to a Conway form $[[a_1],[a_2],\dots,[a_m]]$ with integers $a_i$, built by alternately adding $a_i$ horizontal or vertical half-twists, and its fraction is the continued fraction

$$
F = a_m + \cfrac{1}{a_{m-1} + \cfrac{1}{\ddots + \cfrac{1}{a_1}}} \in \mathbb{Q} \cup \{\infty\},
$$

with the conventions $1/0 = \infty$ and $1/\infty = 0$.

**Theorem.** (a) The fraction $F(T)$ is well defined, that is, independent of the Conway form chosen for $T$, and is an isotopy invariant rel boundary. (b) Two rational tangles $T$ and $T'$ are isotopic rel boundary if and only if $F(T) = F(T')$, and every element of $\mathbb{Q} \cup \{\infty\}$ is the fraction of a rational tangle. (c) Write $F(T) = p/q$ and $F(T') = p'/q'$ in lowest terms with $p, p' \ge 1$ (taking $\infty = 1/0$), and assume neither fraction is $0$. Then the numerator closures $N(T)$ and $N(T')$ are isotopic unoriented links in $S^3$ if and only if $p = p'$ and either $q \equiv q' \pmod p$ or $q q' \equiv 1 \pmod p$. The closure $N(T)$ for $F(T) = 0$ is the two-component unlink, which is not of this form.

## Context

Rational tangles model short stretches of DNA bound by recombinases and topoisomerases, and their arithmetic underlies the tangle calculus for enzyme mechanisms. The closure statement classifies the two-bridge knots and links that dominate observed DNA knot spectra.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (a) one defines an invariant directly, for instance the ratio of the bracket polynomial evaluations of the two closures at a suitable root of unity or the electrical conductance of the coloring matrix, and checks that it transforms by $F \mapsto F + 1$ under a horizontal twist and $F \mapsto 1/(1/F + 1)$ under a vertical twist. For (b), surjectivity follows from continued fraction expansions; injectivity uses flypes to bring any Conway form to an alternating canonical form with all $a_i$ of the same sign and $|a_1| \ge 2$ when $m \ge 2$, together with uniqueness of such continued fractions. For (c), Schubert's theorem is proved either through the lens space $L(p,q)$ that is the double branched cover of $N(T)$ and the Reidemeister-Brody classification of lens spaces up to homeomorphism, or combinatorially by analyzing which rational tangles can produce a given closure. Prerequisites are the invariance of the fraction under Reidemeister moves in the ball, the flype lemma for rational tangles, uniqueness of regular continued fractions, and the classification of lens spaces.

## Sources

- [J. R. Goldman, L. H. Kauffman, Rational tangles, Advances in Applied Mathematics 18 (1997) 300-332](https://doi.org/10.1006/aama.1996.0511)
