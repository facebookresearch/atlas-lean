# A Hall interval excludes values for the other variables

Let $X_1,\ldots,X_n$ be distinct variables subject to ALLDIFFERENT, with nonempty finite integer domains $D_1,\ldots,D_n$. Let $I=[a,b]$ be a Hall interval: exactly $b-a+1$ indices belong to $H=\{i:D_i\subseteq I\}$. In every tuple of pairwise distinct integers $x_j\in[\min D_j,\max D_j]$, the indices in $H$ use every value of $I$, and $x_j\notin I$ for every $j\notin H$. Thus no value of $D_j\cap I$ has an interval support when $j\notin H$.

## Depends on

- [The ALLDIFFERENT constraint](alldifferent-constraint.md): values must be pairwise distinct.
- [Hall intervals](hall-interval.md): defines the set of contained domains and the equality of cardinalities.
- [Bounds and range consistency](../bounds-and-range-consistency.md): defines interval support using the other variables' integer hulls.

## Proof depends on

None.

## Expansion

Bessiere et al. count the $b-a+1$ distinct values that the variables in $H$ must take inside $I$ in a bound support. These exhaust $I$ before any of the other variables is assigned a value.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, [“Decompositions of All Different, Global Cardinality and Related Constraints”](https://www.ijcai.org/Proceedings/09/Papers/077.pdf), IJCAI 2009, §3, p. 420, paragraph before Example 1.
- C.-G. Quimper, A. López-Ortiz, P. van Beek and A. Golynski, [“Improved Algorithms for the Global Cardinality Constraint”](https://cs.uwaterloo.ca/~vanbeek/Publications/cp04b.pdf), CP 2004, §5, Lemma 3 (attributed to M. Leconte); the ALLDIFFERENT case has lower capacities zero and upper capacities one.
