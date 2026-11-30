# Finite-order independence and lifting unitaries

Let $A,B\subset(P,\tau)$ be unital von Neumann subalgebras. An alternating centered word of length $k$ is a product $x_1\cdots x_k$ with each $x_i$ in $A$ or $B$, adjacent choices in different algebras, and $\tau(x_i)=0$. The survey calls $A,B$ $k$-independent if the trace of every such word of exactly length $k$ is zero. This is the survey's indexing convention; it is not replaced by an at-most-$k$ convention.

In this survey, plain independence means $2$-independence, equivalently

$$\tau(ab)=\tau(a)\tau(b)\quad(a\in A,\ b\in B).$$

For unitaries $u,v$, apply the definition to $W^*(u)$ and $W^*(v)$. Freely independent algebras have vanishing trace for all finite alternating centered words. These plain-independence and free-independence conventions agree with Definition 2.14 of Kunnawalkam Elayavalli and Patchell, applied to the centered parts of the subalgebras.

A unitary lift of $u\in N^{\mathcal U}$ is a sequence of unitaries $(u_n)$ representing $u$ in the tracial quotient. **Reading convention for Problem 30.** Interpret the survey's pairwise-independence wording at a common index: $u_n$ and $v_n$ are independent, not every pair of coordinates from the two sequences.

**Reading note for Problem 31.** The cited Patchell–Shiner v1 and Ma–Wu–Ye v1 preprints use cumulative conditions up to a bound indexed by pairs of letters; those parameters are not substituted for the survey's exact word length here. Patchell–Shiner state the fixed-order property for all indices sufficiently large, with a threshold that may depend on the order. In particular, each fixed finite order holds on a $\mathcal U$-large set. They do not state that every order holds at every index. This records the scope of the cited theorem statement, not verification of its proof. The survey's subsequent remark is read as commentary, not a second definition of $k$-independence.

## Depends on

- [Tracial-ultraproduct conventions](tracial-ultraproduct-conventions.md)

## Proof depends on

No solution to a question is assumed by these definitions.

## Expansion

Define the generated von Neumann algebras, centered alternating words and quotient representatives. State the precise order of the integer and index quantifiers, and translate any selected lifting theorem into the same length convention, without promoting a preprint claim to a proved prerequisite.

## Sources

- [Elayavalli, survey v3, lifting-problems section](https://arxiv.org/abs/2511.20377v3).
- [Kunnawalkam Elayavalli and Patchell, Sequential commutation in tracial von Neumann algebras, Journal of Functional Analysis 288 (2025), 110719](https://doi.org/10.1016/j.jfa.2024.110719).
- [Version read: arXiv:2311.06392v4, Definition 2.14](https://arxiv.org/abs/2311.06392v4).
- [Patchell and Shiner, Lifting for N-independent sets in II_1 factors, v1; source of the reading note, not a settled resolution](https://arxiv.org/abs/2609.10087v1).
- [Ma, Wu and Ye, Orthogonal lifting and amenability in ultrapowers, v1; source of the reading note, not a settled resolution](https://arxiv.org/abs/2611.29924v1).
