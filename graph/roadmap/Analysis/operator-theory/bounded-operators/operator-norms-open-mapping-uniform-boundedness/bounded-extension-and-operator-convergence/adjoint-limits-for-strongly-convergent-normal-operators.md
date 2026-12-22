# Adjoint limits for strongly convergent normal operators

Let $A_n,A$ be bounded operators on a separable complex Hilbert space. If $A_n x\to Ax$ in norm for every $x$, then $A_n^*\to A^*$ in the weak operator sense: $\langle y,A_n^*x\rangle\to\langle y,A^*x\rangle$ for all $x,y$. If in addition every $A_n$ **and the limit $A$** are normal (that is, $T^*T=TT^*$ for each $T$ among $A_1,A_2,\ldots,A$), then $A_n^*x\to A^*x$ in norm for every $x$. The input hypothesis is strong operator convergence, not convergence in operator norm.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): with the inner product linear in its second slot, $\langle y,A_n^*x\rangle=\langle A_n y,x\rangle$.
- [Strong convergence of bounded operators](strong-convergence-of-operators.md)

## Proof depends on

- [Radon–Riesz theorem, inner-product form](../../../../hilbert-spaces/radon-riesz-property/tendsto-of-tendsto-inner-and-tendsto-nor.md): weak convergence together with convergence of the vector norms yields strong convergence.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): pairing $(A_n-A)y$ with fixed $x$ gives the weak conclusion. For each fixed $x$, normality gives $\|A_n^*x\|=\|A_nx\|\to\|Ax\|=\|A^*x\|$. Lemma 1.12(iv), applied to the weakly convergent vectors $A_n^*x$, gives their norm convergence to $A^*x$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=69), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.6, (1.50)–(1.55), pp. 56–57; the normal-operator conclusion is stated following (1.55) and uses Lemma 1.12(iv), p. 56. Problem 1.14, p. 55, asks for the vector-norm characterization of normality. Pinned Mathlib proves [that characterization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L411-L423) and [weak-operator continuity of adjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/WeakOperatorTopology.lean#L81-L93); neither declaration by itself is the strong-adjoint conclusion.
