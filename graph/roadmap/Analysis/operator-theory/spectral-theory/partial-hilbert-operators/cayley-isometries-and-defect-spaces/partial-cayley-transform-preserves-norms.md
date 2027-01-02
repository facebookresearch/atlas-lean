# The partial Cayley transform preserves norms

**Lemma (Teschl, §2.6, (2.105) and proof of Theorem 2.26, p. 91).** Let $A$ be a densely defined symmetric linear operator on a separable complex Hilbert space $H$, with domain $D(A)\subseteq H$. Write $i$ for the imaginary unit and $I$ for the identity on $H$. The Cayley transform is the linear map $V:\operatorname{Ran}(A+iI)\to\operatorname{Ran}(A-iI)$ given by $V((A+iI)x)=(A-iI)x$ for $x\in D(A)$. It preserves the norm inherited from $H$: for every $y\in\operatorname{Ran}(A+iI)$, $\|Vy\|=\|y\|$.

Indeed, writing $y=(A+iI)x$, the shifted norm identity gives $\|Vy\|=\|(A-iI)x\|=\|(A+iI)x\|=\|y\|$.

## Depends on

- [Symmetric operator](../../../symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Shifted norm identity for symmetric operators](shifted-norm-identity-for-symmetric-operators.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=103), second edition, AMS Graduate Studies in Mathematics 157, §2.6, (2.105) and the norm calculation in the proof of Theorem 2.26, p. 91.
