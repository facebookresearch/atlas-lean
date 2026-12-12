# Kauffman-Murasugi-Thistlethwaite Alternating Crossing Number Theorem

A connected reduced alternating diagram with $n$ crossings realizes the crossing number of its link, and the span of the link's Jones polynomial equals $n$; this settles Tait's first conjecture.

A link diagram is a regular projection of a tame link $L \subset S^3$ to $S^2$ with over/under information at each of its finitely many double points (crossings). A diagram $D$ is connected if its projection is a connected subset of $S^2$; it is alternating if one meets over- and under-crossings alternately along every component; it is reduced if it has no nugatory crossing, that is, no crossing whose removal disconnects the projection. The crossing number $c(L)$ is the minimum number of crossings over all diagrams of $L$. For an oriented link the Jones polynomial $V_L(t)$ is a Laurent polynomial in $t^{1/2}$ with integer coefficients, and $\operatorname{span} V_L$ denotes the difference between its largest and smallest exponents; the span does not depend on the choice of orientation.

**Theorem.** Let $D$ be a connected, reduced, alternating diagram with $n \ge 0$ crossings of a link $L$, with any orientation. Then

$$
\operatorname{span} V_L(t) = n \quad \text{and} \quad c(L) = n .
$$

In particular any two connected reduced alternating diagrams of the same link have the same number of crossings.

## Context

Crossing number is the basic complexity measure of molecular knots and catenanes; for alternating examples such as the trefoil, the figure-eight knot and the Solomon link it can be read off from any reduced alternating drawing. The theorem was the first major application of the Jones polynomial to classical questions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Using the Kauffman bracket state sum, $\langle D \rangle$ is a sum over the $2^n$ smoothings of $D$, and the extreme $A$-degree and $A^{-1}$-degree contributions come from the all-$A$ and all-$B$ states. For any connected diagram with $n$ crossings one shows $\operatorname{span} \langle D \rangle \le 2n + 2(s_A + s_B) - 4$, where $s_A$ and $s_B$ count the circles of the two extreme states, and an Euler characteristic count gives $s_A + s_B \le n + 2$, so $\operatorname{span} \langle D \rangle \le 4n$ and $\operatorname{span} V_L \le n$. For a connected reduced alternating diagram the all-$A$ and all-$B$ states are adequate and $s_A + s_B = n + 2$ by checkerboard coloring, so the extreme coefficients are $\pm 1$ and do not cancel, giving equality. Finally, a link with a connected alternating diagram is non-split, so every diagram of $L$ of $m$ crossings can be taken connected and satisfies $n = \operatorname{span} V_L \le m$. Prerequisites are the Kauffman bracket and its relation $V_L(t) = (-A^{3})^{-w(D)} \langle D \rangle$ at $t = A^{-4}$, the state-counting inequality from Euler's formula on $S^2$, adequacy of reduced alternating diagrams, and non-splitness of links with connected alternating diagrams.

## Sources

- [K. Murasugi, Jones polynomials and classical conjectures in knot theory, Topology 26 (1987) 187-194](https://doi.org/10.1016/0040-9383%2887%2990058-9)
- [M. B. Thistlethwaite, A spanning tree expansion of the Jones polynomial, Topology 26 (1987) 297-309](https://doi.org/10.1016/0040-9383%2887%2990003-6)
