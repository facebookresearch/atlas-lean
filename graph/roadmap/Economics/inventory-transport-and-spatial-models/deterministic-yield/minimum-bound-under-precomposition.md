# A minimum bound under precomposition

Let $X$ and $Y$ be sets and let $P$ be a preordered set. Let $S \subseteq X$, $T \subseteq Y$,
$f : X \to P$ and $g : Y \to X$. Suppose $a \in X$ and $b \in Y$ satisfy

- $f(a) \le f(x)$ for every $x \in S$,
- $g(y) \in S$ for every $y \in T$, and
- $g(b) = a$.

Then $(f \circ g)(b) \le (f \circ g)(y)$ for every $y \in T$.
Neither $a \in S$ nor $b \in T$ is required. The sets $S$ and $T$ need not be nonempty.
