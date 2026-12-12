# Reductions with a constant number of linear-size instances

For computational problems $P$ and $Q$ and an overhead function $f$, Gajentaan and Overmars say that $P$ is **$f(n)$-solvable using $Q$** if every instance of $P$ of size $n$ can be solved using a constant number of instances of $Q$, each of size $O(n)$, and $O(f(n))$ additional time. The time spent solving the instances of $Q$ is not part of the additional time. Their geometric reductions use the real RAM.

## Depends on

- [The real RAM](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md) (the machine model only).

## Proof depends on

None.

## Sources

- A. Gajentaan and M. H. Overmars, [On a class of $O(n^2)$ problems in computational geometry](https://doi.org/10.1016/0925-7721%2895%2900022-2), *Computational Geometry* 5 (1995), pp. 166–167, §2, Definition 2.1.
