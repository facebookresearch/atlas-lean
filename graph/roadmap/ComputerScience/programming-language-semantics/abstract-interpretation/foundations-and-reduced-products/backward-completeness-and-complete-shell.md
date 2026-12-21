# Backward completeness and minimal complete shells

In abstract interpretation, backward completeness requires $\rho \circ f \circ \rho = \rho \circ f$ while forward completeness requires $f(\rho(C)) \subseteq \rho(C)$, and both admit unique coarsest complete domain refinements (forward for any $f$; backward for completely additive $f$).

Let $(C, \sqsubseteq)$ be a [complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md), let $f : C \to C$ be a concrete semantic transformer, and identify abstract domains of $C$ (up to isomorphism of [Galois insertions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md) $(\alpha, \gamma)$) with upper closure operators $\rho = \gamma \circ \alpha \in \operatorname{uco}(C)$, ordered pointwise ($\rho_1 \sqsubseteq \rho_2 \iff \rho_2(C) \subseteq \rho_1(C)$, so smaller operators are more precise). Equivalently, each $\rho \in \operatorname{uco}(C)$ is determined by its image $\rho(C)$, a Moore family (subset of $C$ closed under arbitrary meets in $C$).

1. **Backward versus forward completeness.** For monotone $f : C \to C$, $\rho$ is *backward complete* (standard completeness) for $f$ if $\rho \circ f \circ \rho = \rho \circ f$ (equivalently $\alpha \circ f = (\alpha \circ f \circ \gamma) \circ \alpha$), and *forward complete* for $f$ if $\rho \circ f \circ \rho = f \circ \rho$ (equivalently $f(\rho(C)) \subseteq \rho(C)$, or $f \circ \gamma = \gamma \circ (\alpha \circ f \circ \gamma)$). Backward and forward completeness are incomparable in general.
2. **Forward-complete shell.** For any map $f : C \to C$ (no additivity or monotonicity hypothesis required), the family of Moore families containing $\rho(C)$ and closed under $f$ is closed under arbitrary set intersections. Taking the intersection yields a unique coarsest (greatest in $\operatorname{uco}(C)$) forward-complete refinement $\mathcal{S}_F^f(\rho) \sqsubseteq \rho$, obtained by closing $\rho(C)$ under $f$ and arbitrary meets in $C$.
3. **Backward-complete shell for completely additive transformers.** Suppose $f : C \to C$ preserves arbitrary suprema, so it admits a right adjoint $f^+ : C \to C$ ($f(x) \sqsubseteq y \iff x \sqsubseteq f^+(y)$). Then $\rho$ is backward complete for $f$ if and only if $f^+(\rho(C)) \subseteq \rho(C)$. Consequently, intersecting all Moore families containing $\rho(C)$ and closed under $f^+$ yields the unique coarsest backward-complete refinement $\mathcal{S}_B^f(\rho) \sqsubseteq \rho$.

**Proof of equivalence in item 3.** If $f^+(\rho(C)) \subseteq \rho(C)$, then for any $x \in C$, $f(x) \sqsubseteq \rho(f(x))$ gives $x \sqsubseteq f^+(\rho(f(x))) \in \rho(C)$, whence $\rho(x) \sqsubseteq f^+(\rho(f(x)))$, so $f(\rho(x)) \sqsubseteq \rho(f(x))$ and $\rho(f(\rho(x))) \sqsubseteq \rho(f(x))$; monotonicity gives equality. Conversely, if $\rho \circ f \circ \rho = \rho \circ f$ and $y \in \rho(C)$, then $f(f^+(y)) \sqsubseteq y$ implies $f(\rho(f^+(y))) \sqsubseteq \rho(f(\rho(f^+(y)))) = \rho(f(f^+(y))) \sqsubseteq \rho(y) = y$, so $\rho(f^+(y)) \sqsubseteq f^+(y)$ and hence $f^+(y) \in \rho(C)$.

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Proof depends on

- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)
- [Sound and complete abstractions are optimal](../../static-analysis/sound-optimal-and-complete-abstractions/sound-and-complete-abstractions-are-optimal.md)
- [The fixed points of a monotone map form a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/fixed-points-complete-lattice.md)

## Sources

- R. Giacobazzi, F. Ranzato, and F. Scozzari, "Making abstract interpretations complete", *Journal of the ACM* 47(2):361–416, 2000, Sections 4–5, <https://doi.org/10.1145/333979.333989>
- R. Giacobazzi and E. Quintarelli, "Incompleteness, counterexamples, and refinements in abstract model-checking", *SAS 2001*, LNCS 2126, Springer, 2001, pp. 356–373, <https://doi.org/10.1007/3-540-47764-0_20>
