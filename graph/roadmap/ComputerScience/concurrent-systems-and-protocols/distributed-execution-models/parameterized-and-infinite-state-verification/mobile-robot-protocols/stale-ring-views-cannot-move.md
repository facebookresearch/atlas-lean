# Stale views prescribe no move in uniquely sequentializable ring protocols

Fix $k\ge 1$ robots. On a ring of size $n\ge k$, their positions are residues modulo $n$, possibly with repetitions. A robot's clockwise view is obtained by sorting the clockwise offsets to the other $k-1$ robots, taking each offset in $\{1,\ldots,n\}$ so that an offset to the same position is $n$. Insert $0$ at the beginning and $n$ at the end and take consecutive differences. The opposite view reverses the prefix through the last nonzero entry and leaves the trailing zeros in place.

A protocol uses a quantifier-free Presburger predicate on views, meaning a Boolean combination of linear comparisons and congruences with constant moduli. It never accepts both members of a distinct pair of opposite views. The permitted displacement set is $\{+1\}$ if only the clockwise view is accepted, $\{-1\}$ if only the opposite view is accepted, $\{-1,+1\}$ if the views coincide and are accepted, and $\{0\}$ if neither view is accepted. Suppose that on every ring of size at least $k$, in every position tuple, at most one robot has a nonzero displacement permitted by its current view.

Start all robots ready to look. Each asynchronous step selects one robot. If it is ready to look, it records its current clockwise view, keeps its position, and becomes ready to move. If it is ready to move, it chooses a displacement permitted by its recorded view, adds it to its position modulo $n$, leaves the recorded view unchanged, and becomes ready to look. All other robots keep their positions, readiness states, and recorded views. At every state reached in this way, if a robot is ready to move and its recorded view differs from its current clockwise view, the only displacement permitted by the recorded view is $0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Arnaud Sangnier, Nathalie Sznajder, Maria Potop-Butucaru and Sébastien Tixeuil, "Parameterized Verification of Algorithms for Oblivious Robots on a Ring", Formal Methods in Computer-Aided Design (FMCAD), 2017, doi:10.23919/FMCAD.2017.8102262; arXiv:1706.05193v1, Sections 2.1–2.2 and Appendix A, property (P) in the proof of Theorem 1, p. 19.
