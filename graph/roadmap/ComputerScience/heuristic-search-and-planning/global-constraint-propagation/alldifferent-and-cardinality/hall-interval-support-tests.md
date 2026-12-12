# Hall-interval tests for the existence of range supports

For distinct variables $X_1,\ldots,X_n$ with nonempty finite integer domains $D_i$, an interval support for $v\in D_i$ assigns $X_i=v$ and assigns pairwise different values to all the variables, taking each other value from $[\min D_j,\max D_j]$. Which Hall-interval tests suffice to guarantee such a support for every remaining value?

Distinguish an interval containing more domains than values from one containing exactly as many. The proof obligation is to connect the failure test and the removal of Hall intervals from outside domains to the **existence** of supports, not just to the exclusion of unsupported values. An expansion should identify the feasibility hypothesis at each step and distinguish a criterion for every domain value from one for the two endpoints alone.

## Depends on

- [The ALLDIFFERENT constraint](alldifferent-constraint.md): the constraint for which supports are sought.
- [Hall intervals](hall-interval.md): the two interval counts to distinguish.
- [Bounds and range consistency](../bounds-and-range-consistency.md): which values must have interval supports.

## Proof depends on

- [Hall-interval exclusion](hall-interval-exclusion.md): the necessary pruning direction.
- [Hall-interval criterion for bounds consistency](hall-interval-bounds-criterion.md): the endpoint test for the bounds-consistent starting point of Quimper et al.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, [“Decompositions of All Different, Global Cardinality and Related Constraints”](https://www.ijcai.org/Proceedings/09/Papers/077.pdf), IJCAI 2009, §3, proof of Theorem 1, p. 420, citing M. Leconte, “A bounds-based reduction scheme for constraints of difference”, *Constraint-96 International Workshop on Constraint-Based Reasoning*, 1996, pp. 19–28.
- J.-F. Puget, [“A Fast Algorithm for the Bound Consistency of Alldiff Constraints”](https://cdn.aaai.org/AAAI/1998/AAAI98-051.pdf), AAAI 1998, §2, Proposition 3 (endpoint criterion), and §3, Algorithm 1 and the discussion of Leconte's interval removal.
- C.-G. Quimper, A. López-Ortiz, P. van Beek and A. Golynski, [“Improved Algorithms for the Global Cardinality Constraint”](https://cs.uwaterloo.ca/~vanbeek/Publications/cp04b.pdf), CP 2004, §5, Lemma 3 and the bounds-consistent starting point in §5.1.
