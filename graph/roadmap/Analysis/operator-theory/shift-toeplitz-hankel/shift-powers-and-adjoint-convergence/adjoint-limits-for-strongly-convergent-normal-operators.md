# Adjoint limits for strongly convergent normal operators

Let $A_n,A$ be bounded operators on a separable complex Hilbert space. If $A_n x\to Ax$ in norm for every $x$, then $A_n^*\to A^*$ in the weak operator sense: $\langle y,A_n^*x\rangle\to\langle y,A^*x\rangle$ for all $x,y$. If in addition every $A_n$ **and the limit $A$** are normal (their products with their own adjoints commute), then $A_n^*x\to A^*x$ in norm for every $x$. The input hypothesis is strong operator convergence, not convergence in operator norm.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/bounded-linear-operator.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/hilbert-adjoint-operator.md): with the inner product linear in its second slot, $\langle y,A_n^*x\rangle=\langle A_n y,x\rangle$.
- [Strong operator convergence characterized by weak operator convergence](../../bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): pairing $(A_n-A)y$ with fixed $x$ gives the weak conclusion. For normal $T$, $\|T^*x\|^2=\langle x,TT^*x\rangle=\langle x,T^*Tx\rangle=\|Tx\|^2$. Apply this both to $A_n$ and to $A$: the adjoint images converge weakly and their norms converge to the norm of the weak limit. Expanding the squared norm of their difference gives strong convergence.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=69), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.6, (1.50)–(1.55), pp. 56–57; the normal-operator conclusion is stated following (1.55) and uses Lemma 1.12(iv), p. 56. Problem 1.14 is referenced for the adjoint-norm equality, not as the sole source for the convergence conclusion.
