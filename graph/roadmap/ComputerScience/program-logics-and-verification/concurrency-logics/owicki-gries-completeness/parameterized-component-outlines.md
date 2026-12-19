# Proof outlines for parameterized components

Let $S(i,n)$ be the instance of a component scheme at size $n\ge 1$ and index $1\le i\le n$, with state space $\Sigma$. A parameterized proof outline $A$ assigns a function of $(i,n)$ with values in the subsets of $\Sigma$ to each of the following positions:

- the entry to each subprogram occurrence not strictly inside an atomic region, including the entry to the region itself;
- the exit of the whole component.

Write $A(S(i,n))$ for the resulting annotated component, and $\mathrm{pre}$ and $\mathrm{post}$ for its first and last assertions. The positions belong to the scheme; the sets at those positions can vary with both parameters.

The outline is **valid** for partial correctness if and only if, for every such $n,i$, every computation of $S(i,n)$ from a state in $\mathrm{pre}(A(S(i,n)))$ satisfies the annotation at each position it reaches. In particular a computation reaching the exit must end in $\mathrm{post}(A(S(i,n)))$. This condition does not require termination.

## Depends on

- [Instantiation of a parameterized parallel program](parameterized-parallel-programs.md)
- [Proof outlines and interference freedom](../proof-outlines-and-interference-freedom.md)

## Proof depends on

None.

## Sources

- L. Prensa Nieto, [*Completeness of the Owicki-Gries System for Parameterized Parallel Programs*](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.dvi.gz), FMPPTA at IPDPS 2001, author copy, §2.3, p. 4 (annotation positions and Definition 2.1), §3.2, p. 6 (set-valued assertions indexed by the parameters). [IEEE proceedings edition](https://doi.org/10.1109/IPDPS.2001.925138), pp. 1534–1541 (not read; unverified).
