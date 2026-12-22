# Invariant dense subspaces are cores for a unitary group generator

Let $U$ be a weakly continuous one-parameter unitary group on a separable complex Hilbert space $H$: each coefficient $t\mapsto\langle y,U(t)x\rangle$ is continuous for $x,y\in H$. Write $A$ for its generator with the convention $Ax=i\left.\frac{d}{dt}U(t)x\right|_{t=0}$ on the domain of the norm derivative. Suppose that $M$ is a linear subspace of $D(A)$, dense in $H$, and that $U(t)M\subseteq M$ for every $t\in\mathbb R$. Then $A$ restricted to $M$ is essentially self-adjoint: the closure of its graph is the graph of the self-adjoint operator $A$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Infinitesimal generator of a one-parameter unitary group](generator-of-a-one-parameter-unitary-group.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Submodule](../../../../../Algebra/modules/submodule.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../strongly-continuous-contraction-semigroups.md) — the graph-closure definition of a core.

## Proof depends on

- [Symmetric operator](../../../symmetric-and-closed-unbounded-operators/symmetric-operator.md)

## Expansion

- Prove that a [symmetric operator](../../../symmetric-and-closed-unbounded-operators/symmetric-operator.md) $T$ on $H$ is essentially self-adjoint when $\operatorname{Ker}(T^*-z)=\operatorname{Ker}(T^*-\bar z)=\{0\}$ for one $z\in\mathbb C\setminus\mathbb R$ (Teschl, 2014, §2.2, Corollary 2.8, p. 75).
- Prove that for $z\in\mathbb C\setminus\mathbb R$ every $\varphi\in\operatorname{Ker}((A|_M)^*-\bar z)$ is orthogonal to $M$, so that $\operatorname{Ker}((A|_M)^*-\bar z)=\{0\}$ (Teschl, 2014, §5.1, proof of Theorem 5.3, p. 147, and Corollary 5.4, p. 148).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §5.1, Corollary 5.4, p. 148, in the setting of Theorem 5.3, p. 147; §2.2, the definition of a core after (2.40), p. 71; §1.2, p. 48 (separability convention).
