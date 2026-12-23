# Norm bounds and dense-set tests for strong and weak operator convergence

Let $(T_n)_{n\in\mathbb N}$ be a sequence of bounded linear operators on a separable complex Hilbert space $H$, and let $T$ be a bounded linear operator on $H$. Strong operator convergence to $T$ tests $T_nx\to Tx$ in norm for each $x\in H$. Weak operator convergence to $T$ tests the scalar limits $\langle y,T_nx\rangle\to\langle y,Tx\rangle$ for each $x,y\in H$, with the inner product linear in its second argument.

1. If $T_n$ converges to $T$ in either the strong or the weak operator topology, then for every real $a<\|T\|$ there is an index $N$ such that $\|T_n\|>a$ for all $n\ge N$, where the norms are operator norms.
2. The operator norms $\|T_n\|$ are bounded by a common constant if $(T_nx)_n$ is norm Cauchy for every $x\in H$. They are also bounded by a common constant if $(\langle y,T_nx\rangle)_n$ is Cauchy in $\mathbb C$ for every $x,y\in H$.
3. Suppose the operator norms $\|T_n\|$ are uniformly bounded, and let $D$ be a norm-dense subset of $H$. If $T_nx\to Tx$ in norm for every $x\in D$, then $T_n$ converges strongly to $T$. If $\langle y,T_nx\rangle\to\langle y,Tx\rangle$ for every $x\in D$ and every $y\in H$, then $T_n$ converges weakly to $T$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)
- [Strong operator convergence characterized by weak operator convergence](../../tendsto-apply-iff-tendsto-inner-and-tend.md): the pointwise and inner-product tests for the two topologies.
- [Complete uniform space](../../../../../Topology/uniform-spaces/complete-space.md): the metric Cauchy condition for the vector and scalar sequences.
- [A set is dense iff it meets every nonempty basis element](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md)

## Proof depends on

- [Operator norm as a supremum of matrix coefficients](../operator-norm-as-a-supremum-of-matrix-coefficients.md)
- [Boundedness of a Cauchy sequence](../../../../sequences-and-series/limits-of-real-sequences/cauchy-bounded.md)
- [Weak Cauchy sequences in a Hilbert space are norm bounded](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/weak-cauchy-sequences-are-norm-bounded.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](uniform-boundedness-principle.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md): the triangle inequality in the dense-set estimate.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, 2014, §1.6, Lemma 1.14(i)–(iii) and its weak version, pp. 57–58. For the conventions, see §1.1, p. 43 (inner product), §1.2, p. 48 (separability), and §1.6, (1.49)–(1.51), pp. 55–57. The proof refers to the argument of Lemma 1.12(ii), p. 56, and to §2.2, (2.14), p. 66.

## Related topics

- [Weakly bounded sets of operators are bounded](exists-bound-op-norm-of-forall-inner-bou.md)
