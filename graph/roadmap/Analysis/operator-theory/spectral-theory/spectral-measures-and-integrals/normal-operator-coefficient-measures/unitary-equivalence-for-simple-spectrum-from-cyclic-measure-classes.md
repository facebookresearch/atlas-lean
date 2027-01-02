# For simple spectrum the cyclic measure class determines unitary equivalence

Let $A_j$ be a possibly unbounded self-adjoint operator on a nonzero separable complex Hilbert space $H_j$, for $j=1,2$. Suppose each has simple spectrum, meaning it has a cyclic vector $v_j$: the span of the vectors $P_j(E)v_j$ for Borel sets $E\subseteq\mathbb R$ is dense in $H_j$, where $P_j$ is its spectral measure. Write $\mu_j(E)=\|P_j(E)v_j\|^2$.

There is a unitary $U:H_1\to H_2$ such that $U D(A_1)=D(A_2)$ and $UA_1x=A_2Ux$ for every $x\in D(A_1)$ if and only if $\mu_1$ and $\mu_2$ have the same Borel null sets. The unitary is not required to send $v_1$ to $v_2$; equality of the two measures is not required.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../unbounded-self-adjoint-and-trace-class-operators.md): the spectral projection measure of each self-adjoint operator.
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md): self-adjointness and equality of operators take their actual domains into account.
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the ambient complex Hilbert spaces are separable.
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md): a vector and its spectral projections give a finite positive scalar measure on the real line.
- [Absolute continuity of a vector measure with respect to another](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md): mutual absolute continuity requires both directions of null-set preservation.

## Proof depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the multiplication representations act on these spaces.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../separable-unbounded-spectral-multiplication.md): use the cyclic representation from (3.35)–(3.38), in which the operator is multiplication by the real coordinate $t$ on the domain of those $g$ with $tg\in L^2(\mu_j)$; a general separable multiplication model alone need not identify the measure of the specified cyclic vector.
- [Lebesgue decomposition theorem](../../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md): the cyclic measures are finite. If $\mu_1\ll\mu_2$, the singular part is zero, giving $w=d\mu_1/d\mu_2$; mutual absolute continuity makes $w>0$ almost everywhere for $\mu_2$, and finiteness gives $w<\infty$ almost everywhere.
- [Integrating against a Radon–Nikodym derivative](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md): apply the identity to $|g|^2$ and $|tg|^2$. Multiplication by $\sqrt w$ is isometric from $L^2(\mu_1)$ to $L^2(\mu_2)$, with inverse given almost everywhere by division by $\sqrt w$. The second norm identity carries the maximal coordinate-multiplication domains onto each other.
- [Multiplication coordinates for a specified cyclic vector](specified-cyclic-vector-model.md)
- [A unitary coordinate intertwiner determines the measure density](coordinate-intertwiner-density.md)

## Expansion

For the converse of Lemma 3.12, construct the intertwiner between the cyclic multiplication models for the two specified vectors. With $w=d\mu_1/d\mu_2$, show that $g\mapsto\sqrt w\,g$ is unitary with inverse given almost everywhere by division by $\sqrt w$, maps the maximal coordinate-multiplication domains onto one another, and intertwines multiplication by the real coordinate. This is the implication posed in Problem 3.18, p. 117.

## Related topics

- [Changing the generator of a cyclic spectral model](../../spectral-theorem-for-bounded-self-adjoint-operat/changing-the-cyclic-generator.md): for bounded operators the base page distinguishes equality of measures with a specified generator from equivalence of measures without generator matching. For an unbounded operator a cyclic vector need not have a polynomial orbit defined at all, and the intertwiner must carry one operator domain onto the other.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=126), second edition, AMS Graduate Studies in Mathematics 157, §3.2, Lemma 3.12 and its proof, printed p. 114. The reverse implication is stated in the lemma; its proof is posed as an exercise in Problem 3.18, p. 117. For unitary equivalence and cyclic multiplication coordinates see §3.1, (3.34)–(3.38), pp. 105–106, and for simple spectrum as multiplicity one see p. 107, and for the Hilbert-space convention see §2.2, p. 66.
- Pinned PhyslibAlpha: [conjugating a spectral measure and transporting the vector coefficient](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/Conjugation.lean#L157-L194). This transports a given projection-valued measure, not a classification of operators by the measure class of a cyclic vector. Pinned Mathlib: [integration against a Radon–Nikodým density](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/RadonNikodym.lean#L564-L568), a measure-theoretic input for the reverse implication.
