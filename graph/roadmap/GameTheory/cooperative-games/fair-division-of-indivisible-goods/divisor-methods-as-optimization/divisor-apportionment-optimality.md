# Divisor apportionments are the optimal seat vectors

Fix a signpost sequence $s$, a weight vector $v \in [0, \infty)^\ell$ with $v \ne 0$, and a house size $h$ satisfying the house size assumption ($h \ge \#\mathrm{supp}(v)$ if $s$ is impervious). For every feasible $x \in \mathbb{N}^\ell_v$ the following are equivalent:

1. $x \in A_v(h)$;
2. $x$ satisfies the max–min inequality;
3. $x$ minimizes the goal function $F_v$ over all feasible vectors.

Consequently $A_v(h)$ is the set of feasible minimizers of $F_v$, and it is nonempty.

## Depends on

- [Signpost sequences, rounding rules and the divisor apportionment set](signpost-rounding-and-apportionment-set.md)

## Proof depends on

None beyond the statement prerequisites; the proof of Theorem 5.1 compares $F_v(x)$ and $F_v(y)$ coordinate by coordinate using the monotonicity of the signposts, and for the converse applies a transfer of one seat between two parties; nonemptiness follows because the feasible set is finite and nonempty.

## Sources

- N. Gaffke and F. Pukelsheim, "Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems", *Mathematical Social Sciences* 56 (2008), 166–184, <https://doi.org/10.1016/j.mathsocsci.2008.01.004>; published version, deposited on F. Pukelsheim's University of Augsburg page: <https://www.math.uni-augsburg.de/htdocs/emeriti/pukelsheim/2008b.pdf>. Theorem 5.1 and the paragraph after its proof.
