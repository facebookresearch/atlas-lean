# Concretization-only soundness of abstract interpretation

Every abstract pre-fixed point over-approximates the concrete least fixed point whenever a monotone concretization map satisfies local transfer soundness, without requiring an abstraction function or Galois connection.

Let $(C, \sqsubseteq)$ be a [complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md) and let $(A, \le)$ be a preordered set. Let $\gamma : A \to C$ be a monotone map (so $a_1 \le a_2 \implies \gamma(a_1) \sqsubseteq \gamma(a_2)$), let $F : C \to C$ be monotone, and let $F^\sharp : A \to A$ be any function (not necessarily monotone) satisfying the local soundness condition

$$
\forall a \in A, \qquad F(\gamma(a)) \sqsubseteq \gamma(F^\sharp(a)).
$$

Then for every abstract pre-fixed point $a \in A$ satisfying $F^\sharp(a) \le a$, the concretization $\gamma(a)$ is a concrete pre-fixed point of $F$ ($F(\gamma(a)) \sqsubseteq \gamma(a)$), and therefore

$$
\operatorname{lfp}(F) \sqsubseteq \gamma(a),
$$

where $\operatorname{lfp}(F)$ is the [least fixed point](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md) of $F$ in $C$.

This formulation applies to numerical domains such as closed convex polyhedra in $\mathbb{R}^n$ ($n \ge 2$) and rational intervals $\mathcal{I}(\mathbb{Q})$, where no left adjoint $\alpha$ exists.

**Proof.** Assume $F^\sharp(a) \le a$. By local soundness and monotonicity of $\gamma$,

$$
F(\gamma(a)) \sqsubseteq \gamma(F^\sharp(a)) \sqsubseteq \gamma(a).
$$

Hence $\gamma(a)$ is a pre-fixed point of $F$ in $C$. Since $\operatorname{lfp}(F)$ lies below every pre-fixed point of $F$, $\operatorname{lfp}(F) \sqsubseteq \gamma(a)$.

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)

## Proof depends on

- [The least fixed point is the least pre-fixed point](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp-le.md)

## Sources

- P. Cousot and R. Cousot, "Abstract interpretation frameworks", *Journal of Logic and Computation* 2(4):511–547, 1992, Section 4.3, <https://doi.org/10.1093/logcom/2.4.511>
- P. Cousot, *Principles of Abstract Interpretation*, MIT Press, 2021
