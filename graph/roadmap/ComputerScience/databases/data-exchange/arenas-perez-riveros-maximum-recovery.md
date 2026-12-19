# Arenas-Perez-Riveros: every st-tgd mapping has a maximum recovery

Maximum recoveries are reverse schema mappings that bring back the largest amount of sound source information; every mapping given by FO-to-CQ dependencies, in particular every st-tgd mapping, has one, and for st-tgd mappings they coincide with Fagin inverses whenever an inverse exists.

**Theorem (Arenas, Pérez and Riveros, 2009).** Instances are finite; source instances are ground (over constants). For a mapping $M$ from $\mathbf{S}$ to $\mathbf{T}$, a mapping $M'$ from $\mathbf{T}$ to $\mathbf{S}$ is a *recovery* of $M$ if $(I, I) \in M \circ M'$ for every source instance $I$, and a *maximum recovery* if moreover $M \circ M' \subseteq M \circ M''$ for every recovery $M''$ of $M$. A target instance $J \in \mathrm{Sol}_M(I)$ is a *witness solution* for $I$ if, for every source instance $I'$ with $J \in \mathrm{Sol}_M(I')$, we have $\mathrm{Sol}_M(I) \subseteq \mathrm{Sol}_M(I')$.

1. A mapping $M$ (whose solution sets are nonempty) has a maximum recovery if and only if every source instance has a witness solution.
2. Every mapping specified by a finite set of FO-to-CQ dependencies $\forall \bar x\,(\varphi(\bar x) \to \exists \bar y\, \psi(\bar x, \bar y))$, with $\varphi$ a domain-independent first-order formula over $\mathbf{S}$ and $\psi$ a conjunction of atoms over $\mathbf{T}$, has a maximum recovery; in particular every mapping specified by st-tgds has one.
3. For mappings specified by FO-to-CQ dependencies the paper gives an algorithm computing a maximum recovery, specified by reverse dependencies whose premises are conjunctive queries over $\mathbf T$ that may use a constant predicate and inequalities and whose conclusions are source formulas, in exponential time in the size of the dependencies, and a simplified algorithm for full dependencies running in quadratic time.
4. If $M$ is specified by st-tgds and has an inverse in Fagin's sense, then the inverses of $M$ are exactly its maximum recoveries; and there are st-tgd mappings that have a maximum recovery but no inverse.

## Expansion

For item 4 the key fact is that, for st-tgd mappings, every recovery $M''$ satisfies $\mathrm{Id} \subseteq M \circ M''$, where $\mathrm{Id} = \{(I_1, I_2) : I_1 \subseteq I_2\}$: if $I_1 \subseteq I_2$, take $J \in \mathrm{Sol}(I_2)$ with $(J, I_2) \in M''$, which exists because $(I_2, I_2) \in M \circ M''$; monotonicity of st-tgds gives $J \in \mathrm{Sol}(I_1)$, so $(I_1, I_2) \in M \circ M''$. Hence a Fagin inverse, whose composition is exactly $\mathrm{Id}$, is a maximum recovery, and if an inverse exists then every maximum recovery has composition $\mathrm{Id}$ and is an inverse; this argument uses monotonicity and is not available for arbitrary mappings. For item 1, a witness solution lets one define the reverse mapping that sends each target instance to all sources for which it is a witness, and conversely a maximum recovery yields witnesses. For item 2, the canonical universal solution of $I$ is a witness solution, because the dependencies are positive in the target. Item 3 rewrites target conjunctive queries back into source formulas.

Key unstated prerequisites needed before this node is ready for formalization:

- Recoveries, maximum recoveries and the order on reverse mappings by the composition $M \circ M'$.
- Witness solutions and the existence criterion for maximum recoveries.
- Monotonicity of st-tgd mappings and the inclusion of the subset identity in the composition with any recovery.

## Depends on

- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [Fagin: inverses of schema mappings](fagin-inverse-schema-mappings.md)

## Proof depends on

- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [Fagin: inverses of schema mappings](fagin-inverse-schema-mappings.md)

## Sources

- M. Arenas, J. Pérez and C. Riveros, "The recovery of a schema mapping: bringing exchanged data back", ACM Transactions on Database Systems 34(4) (2009), Article 22, [doi:10.1145/1620585.1620589](https://doi.org/10.1145/1620585.1620589) (existence of maximum recoveries for FO-to-CQ dependencies, the algorithms and the comparison with inverses, stated in the abstract).
