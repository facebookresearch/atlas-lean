# Pointwise demonic and angelic choices

Let $\Sigma$ be a set of states. Monotone predicate transformers are maps
$2^\Sigma \to 2^\Sigma$ that preserve inclusion. Their refinement order is pointwise:
$S \sqsubseteq T$ means $S(R) \subseteq T(R)$ for every $R \subseteq \Sigma$.

For a family $(S_i)_{i \in I}$ of these transformers, *demonic choice* is its infimum
in this complete lattice, and *angelic choice* is its supremum. For each postcondition
$R \subseteq \Sigma$, the two choices are defined by

$$
\left(\bigwedge_{i \in I} S_i\right)(R) = \bigcap_{i \in I} S_i(R),
\qquad
\left(\bigvee_{i \in I} S_i\right)(R) = \bigcup_{i \in I} S_i(R).
$$

For two transformers $S$ and $T$, demonic choice gives $S(R) \cap T(R)$ and angelic
choice gives $S(R) \cup T(R)$. If $I$ is empty, demonic choice returns $\Sigma$ and
angelic choice returns $\varnothing$ for every $R$.

## Depends on

- [Monotone predicate transformers](monotone-predicate-transformers.md)
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)

## Proof depends on

None.

## Sources

- V. Preoteasa, [*Algebra of Monotonic Boolean Transformers*](https://isa-afp.org/release/afp-MonoBoolTranAlgebra-2026-10-26.tar.gz), *Archive of Formal Proofs*, 2011, release of 26 October 2026, introduction and `Mono_Bool_Tran.thy`, lines 151–224, `inf_MonoTran`, `sup_MonoTran`, `Inf_MonoTran` and `Sup_MonoTran` (not read; unverified).
