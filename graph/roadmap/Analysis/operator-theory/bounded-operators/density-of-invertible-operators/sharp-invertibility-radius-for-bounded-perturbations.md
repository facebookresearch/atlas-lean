# Bounded perturbations of a closed operator with bounded inverse

Let $H$ be a separable complex Hilbert space and let $A:D(A)\subset H\to H$ be a closed operator with a bounded everywhere-defined inverse $A^{-1}:H\to H$. If $B:H\to H$ is a bounded linear operator with $\|B\|\,\|A^{-1}\|<1$, then $A+B$, defined on $D(A)$, also has a bounded everywhere-defined inverse.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the perturbation acts on all of $H$. Its operator norm is computed in the Hilbert norm, not the graph norm.
- [Closable operator and its closure](../../symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md): $A$ is closed in the sense of its graph; $A^{-1}$ takes values in $D(A)$. The domain stays $D(A)$ throughout.

## Proof depends on

- [Small perturbations of an invertible element stay invertible](../../../../LinearAlgebra/matrix-decompositions/perturbation-theory-for-linear-systems/condition-number-bound/is-unit-sub.md), applied in the complete normed ring of bounded operators on $H$: since $\|BA^{-1}\|\le\|B\|\,\|A^{-1}\|<1$, the operator $I+BA^{-1}$ has a bounded inverse $S$.
- [The operator norm is submultiplicative](../operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): this gives $\|BA^{-1}\|\le\|B\|\,\|A^{-1}\|$. On $D(A)$ one has $A+B=(I+BA^{-1})A$, so $A^{-1}S$ is bounded, takes values in $D(A)$ and is the two-sided inverse of $A+B$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=100), AMS Graduate Studies in Mathematics 157 (2014), §2.4. Stability under a bounded perturbation is posed as an exercise in Problem 2.18, printed p. 88; the book assumes all Hilbert spaces separable (end of §1.2, p. 48).
