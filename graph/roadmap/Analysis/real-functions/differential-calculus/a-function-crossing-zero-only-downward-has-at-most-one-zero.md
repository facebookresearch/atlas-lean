# A continuous function whose zeros are all downward crossings has at most one zero on an interval

Let $I\subseteq\mathbb R$ be an interval and let $F\colon\mathbb R\to\mathbb R$ be continuous on $I$. Suppose that at every zero $y\in I$ of $F$, $F$ has a derivative $F'(y)<0$. Then $F$ has at most one zero in $I$. The same holds with $F'(y)>0$ at every zero, by applying the statement to $-F$.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Negative derivative at a point: $f$ is above $f(x_0)$ just left and below it just right](local-extrema-and-the-second-derivative-test/eventually-lt-of-has-deriv-at-neg.md): near a zero $y$ with $F'(y)<0$, $F<0$ just to the right of $y$ and $F>0$ just to the left.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): the zero set in $[y_1+\varepsilon,y_2]$ is closed and bounded, hence compact.
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the identity function attains its minimum on that nonempty compact set, the first zero after $y_1+\varepsilon$.
- [Intermediate value theorem](../continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): $F$ cannot change sign between two consecutive zeros.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
