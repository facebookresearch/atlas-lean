# At most $12$ boundary points, for $q$ odd

Let $K$ be a field and $c \ne 0$. The set of
points $(x_1 : y_1 : y_2 : z)$ of $\mathbb{P}^3(K)$ that lie on both quadrics
`PoonenCurve.quadricsOdd c a` and on one of the hyperplanes $y_1 = 0$, $y_2 = 0$, $z = 0$ has
extended cardinality (`Set.encard`) at most $12$: it is finite, with at most $12$ elements.

The proof bounds each hyperplane separately: on $y_1 = 0$ and on $y_2 = 0$ a point has $z \ne 0$
and $x_1/z$ has at most two possible values, each leaving at most two for the remaining
coordinate; on $z = 0$ a point is $(\gamma : 1 : \pm 1 : 0)$ with $\gamma^2 = c$. The theorem states
only the bound for the union, in $\mathbb{P}^3(K)$. Poonen's set $S$ below lies on the
normalization of the projective closure of $X$, over $\overline{\mathbb{F}}_q$, in the inverse
images of these hyperplanes; this theorem does not state that correspondence.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "$X = \overline{X}' - S$ for some finite subscheme with at most 12 geometric points, contained in the inverse images of three hyperplanes: $y_1 = 0$, $y_2 = 0$, and the one at infinity."
