# Fagin: inverses of schema mappings

Fagin defined an inverse of a schema mapping as a reverse mapping whose composition with the original is the subset identity on ground source instances, and showed that a mapping given by source-to-target tgds has an inverse exactly when it has the subset property.

**Theorem (Fagin, 2007).** Fix a source schema $\mathbf S$, a target schema $\mathbf T$ and an infinite set of constants; a *ground* source instance is a finite $\mathbf S$-instance over constants. A *schema mapping* $M$ given by a finite set of source-to-target tgds (st-tgds) $\forall \bar x\,(\varphi_{\mathbf{S}}(\bar x) \to \exists \bar y\, \psi_{\mathbf{T}}(\bar x, \bar y))$, with $\varphi_{\mathbf S}, \psi_{\mathbf T}$ conjunctions of atoms, denotes the set of pairs $(I, J)$ of instances satisfying them; for a source instance $I$, $\mathrm{Sol}_M(I) = \{J : (I, J) \in M\}$. For mappings $M_{12}$ and $M_{23}$, $M_{12} \circ M_{23} = \{(I_1, I_3) : \exists I_2\, (I_1, I_2) \in M_{12} \wedge (I_2, I_3) \in M_{23}\}$. Let $\mathrm{Id} = \{(I_1, I_2) : I_1, I_2 \text{ ground source instances}, \ I_1 \subseteq I_2\}$ be the *subset identity*. A mapping $M'$ from $\mathbf T$ to $\mathbf S$ is a (global) *inverse* of $M$ if $M \circ M'$, restricted to pairs of ground source instances, equals $\mathrm{Id}$. The subset identity, rather than equality, is forced: since st-tgds are monotone, $I_1 \subseteq I_2$ implies $\mathrm{Sol}_M(I_2) \subseteq \mathrm{Sol}_M(I_1)$, so every pair in $\mathrm{Id}$ arises from a composition as soon as $(I_2, I_2)$ does. $M$ has the *subset property* if, for all ground source instances $I_1, I_2$, $\mathrm{Sol}_M(I_2) \subseteq \mathrm{Sol}_M(I_1)$ implies $I_1 \subseteq I_2$. Then:

1. $M$ has an inverse if and only if it has the subset property; in particular an invertible $M$ has the *unique-solutions property*: $\mathrm{Sol}_M(I_1) = \mathrm{Sol}_M(I_2)$ implies $I_1 = I_2$;
2. if $M$ has an inverse, then an inverse can be effectively constructed from $M$; the constructed reverse mapping is in general not specified by st-tgds;
3. more generally, for a class $\mathcal S$ of ground source instances, call $M'$ an *$\mathcal S$-inverse* of $M$ if, for all $I_1, I_2 \in \mathcal S$, $(I_1, I_2) \in M \circ M'$ iff $I_1 \subseteq I_2$; if $\mathcal S$ is the class of ground source instances satisfying a finite set of source dependencies whose chase is finite, then an $\mathcal S$-inverse can be constructed whenever one exists.

## Expansion

Necessity of the subset property: assume $M \circ M' = \mathrm{Id}$ and $\mathrm{Sol}_M(I_2) \subseteq \mathrm{Sol}_M(I_1)$. Since $(I_2, I_2) \in M \circ M'$, there is $J \in \mathrm{Sol}_M(I_2)$ with $(J, I_2) \in M'$; then $J \in \mathrm{Sol}_M(I_1)$, so $(I_1, I_2) \in M \circ M' = \mathrm{Id}$, that is $I_1 \subseteq I_2$. Sufficiency is constructive and follows the paper: for each finite pattern of source facts obtained by chasing the left-hand sides of the st-tgds, the reverse dependencies state that whenever the target contains the image of the pattern under the st-tgds, with the frontier values required to be constants by a constant predicate, the source contains the pattern; the subset property is used to show that every source fact recovered this way is implied, so that the composition is contained in $\mathrm{Id}$, and the converse inclusion comes from monotonicity as noted in the statement. For $\mathcal S$-inverses the patterns are additionally chased with the dependencies defining $\mathcal S$, which is where finiteness of the chase is needed.

Key unstated prerequisites needed before this node is ready for formalization:

- Composition of schema mappings and the subset identity on ground source instances.
- Monotonicity of st-tgd mappings: $I_1 \subseteq I_2$ implies $\mathrm{Sol}(I_2) \subseteq \mathrm{Sol}(I_1)$.
- The chase of source patterns and the paper's construction of reverse dependencies with a constant predicate.

## Depends on

- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [Fagin-Kolaitis-Popa-Tan: composing schema mappings with second-order tgds](fagin-kolaitis-popa-tan-mapping-composition.md)

## Proof depends on

- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [Fagin-Kolaitis-Popa-Tan: composing schema mappings with second-order tgds](fagin-kolaitis-popa-tan-mapping-composition.md)

## Sources

- R. Fagin, "Inverting schema mappings", ACM Transactions on Database Systems 32(4) (2007), Article 25, [doi:10.1145/1292609.1292615](https://doi.org/10.1145/1292609.1292615) (definition of inverses and S-inverses, the subset-property characterization and the construction of inverses).
