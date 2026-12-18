# Ernst-Sumners Rational Tangle Calculus for Site-Specific Recombination

In the tangle model of site-specific recombination with rational tangles, the products of successive rounds of processive Tn3 resolvase recombination determine the unknown tangles uniquely: $O$ has fraction $-1/3$ and $R$ has fraction $1$.

A tangle is a pair $(B, t)$ of a closed $3$-ball and two properly embedded disjoint arcs with endpoints at four fixed boundary points labelled NW, NE, SW, SE. A rational tangle is one homeomorphic as a pair, by a homeomorphism fixing the boundary sphere setwise, to the trivial two-arc tangle; each rational tangle $X$ has a fraction $F(X) \in \mathbb{Q} \cup \{\infty\}$, with $F = n$ for the tangle of $n$ horizontal half-twists, and two rational tangles are isotopic rel boundary if and only if their fractions agree. For tangles $A, B$ let $A + B$ be the horizontal sum, $N(A)$ the numerator closure (joining NW to NE and SW to SE), and write $kR$ for $R + \cdots + R$ with $k$ summands. For $p/q \in \mathbb{Q} \cup \{\infty\}$ in lowest terms, the two-bridge link $b(p,q)$ is $N(X)$ for the rational tangle with $F(X) = p/q$; thus $b(1,q)$ is the unknot, $b(2,1)$ the Hopf link, $b(5,2)$ the figure-eight knot and $b(8,3)$ the Whitehead link, with chirality fixed by this convention.

**Theorem.** (a) If $A$ and $B$ are rational tangles with $F(A) = a/b$ and $F(B) = c/d$ in lowest terms, then $N(A + B)$ is a two-bridge link $b(\alpha, \beta)$ with $\alpha = |ad + bc|$. (b) Let $P$ be the tangle with $F(P) = 0$ and let $O$ and $R$ be rational tangles satisfying

$$
N(O + P) = b(1,1), \quad N(O + R) = b(2,1), \quad N(O + 2R) = b(5,2), \quad N(O + 3R) = b(8,3).
$$

Then $F(O) = -1/3$ and $F(R) = 1$, that is, $O = (-3, 0)$ and $R = (1)$ in Conway notation. Consequently $N(O + 4R) = b(11,3)$, the knot $6_2$.

## Context

The tangle model translates electron-microscope observations of knotted and linked DNA products into equations whose solutions reveal the geometry of the enzyme-DNA synaptic complex. For Tn3 resolvase the solution predicted the fourth-round product, which was later observed.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (a), reduce $B$ to an integer tangle by rotating the closed-up picture, use $F(X + n) = F(X) + n$ for integers $n$, and compute that $N(A + B)$ is the numerator closure of a rational tangle whose fraction has numerator $\pm(ad + bc)$. For (b), the first equation forces $F(O) = 1/y$ with $y \in \mathbb{Z} \cup \{\infty\}$. If neither $O$ nor $R$ is an integer tangle then $N(O + 2R)$ is a Montesinos link with three non-integral rational tangles, whose double branched cover is a Seifert fibered space with three exceptional fibers and hence not a lens space, so it is not two-bridge; if $O$ is integral and $R$ is not, the same argument applied to $N(O + 3R) = N((O + R) + R + R)$ excludes it, and if both are integral the products are torus links $b(m,1)$, excluded by the third equation. In the remaining case $R = n$ is integral and $F(O + kR) = (1 + kyn)/y$, so (a) gives $|1 + yn| = 2$ and $|1 + 2yn| = 5$, hence $yn = -3$; the figure-eight condition leaves $(y, n) = (\mp 3, \pm 1)$, a mirror pair, and the chirality of $b(8,3)$ selects $y = -3$, $n = 1$. Prerequisites are the classification of rational tangles by fraction, the identification of double branched covers of two-bridge links with lens spaces and of Montesinos links with Seifert fibered spaces, and Schubert's classification of two-bridge links.

## Sources

- [C. Ernst, D. W. Sumners, A calculus for rational tangles: applications to DNA recombination, Mathematical Proceedings of the Cambridge Philosophical Society 108 (1990) 489-515](https://doi.org/10.1017/S0305004100069383)
