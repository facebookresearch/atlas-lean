# Closedness of a symmetric operator and its Cayley isometry

Let $A$ be densely defined and symmetric on a separable complex Hilbert space. Define $V$ on $\operatorname{Ran}(A+iI)$ by $V((A+iI)x)=(A-iI)x$ for $x\in D(A)$; its image is $\operatorname{Ran}(A-iI)$. The following four conditions are equivalent: $A$ is closed; $\operatorname{Ran}(A+iI)$ is closed; $\operatorname{Ran}(A-iI)$ is closed; and $V$ is closed as an operator on its given domain. Neither shifted range is required to equal the whole space.

## Depends on

- [Symmetric operator](../../../symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Closedness of a partial linear map](../closed-partial-linear-map.md)

## Proof depends on

- [Adjoint and closure of the inverse of a densely defined operator](../../../symmetric-and-closed-unbounded-operators/adjoint-and-closure-of-the-inverse.md)
- [Closed-domain criterion for bounded partial Hilbert operators](closed-domain-criterion-for-bounded-partial-hilbert-operators.md)
- [The partial Cayley transform preserves norms](partial-cayley-transform-preserves-norms.md)

## Expansion


The partial Cayley transform preserves norms on $\operatorname{Ran}(A+iI)$ by the shifted norm identity. The bounded-domain criterion therefore gives $V$ closed if and only if $\operatorname{Ran}(A+iI)$ is closed. Attach the shifted-range closedness criterion from Teschl, §2.2, Lemma 2.7, pp. 74–75, to connect closedness of $A$ to closedness of each shifted range.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=105), second edition, AMS Graduate Studies in Mathematics 157, §2.6, Lemma 2.28 and the paragraph introducing it, p. 93; the range convention is (2.105), p. 91. For the proof inputs see §2.2, the bounded-operator example on p. 72, Lemma 2.4(iii), pp. 73–74, and Lemma 2.7, pp. 74–75.
- Pinned PhyslibAlpha [defines the partial Cayley expression](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/Cayley/Basic.lean#L138-L145) for a general partial linear map. Its [isometry and surjectivity results for an everywhere-defined Cayley transform](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/Cayley/Basic.lean#L402-L432) assume self-adjointness; [the inverse construction](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/Cayley/Inverse.lean#L74-L81) starts with a unitary on the whole space, with [self-adjoint inverse when the difference from the identity has trivial kernel](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/Cayley/Inverse.lean#L635-L639). These subcases do not establish the four closedness equivalences here.
