# Closed graph theorem for Hilbert spaces

Let $H_1$ and $H_2$ be complex Hilbert spaces, and let $A \colon H_1 \to H_2$ be a linear operator whose domain is all of $H_1$. Its graph is the linear subspace

$$\Gamma(A) = \{(\psi, A\psi) : \psi \in H_1\} \subseteq H_1 \oplus H_2,$$

where $H_1 \oplus H_2$ carries the norm $\|(\psi, \varphi)\| = (\|\psi\|^2 + \|\varphi\|^2)^{1/2}$. Then $A$ is bounded, that is, there is a constant $c \ge 0$ with $\|A\psi\| \le c\,\|\psi\|$ for every $\psi \in H_1$, if and only if $\Gamma(A)$ is a closed subset of $H_1 \oplus H_2$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the graph of an operator and its closedness.
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)

## Proof depends on

- [The adjoint of a partial linear map](../../spectral-theory/partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../uniform-boundedness-principle/uniform-boundedness-principle.md)

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society (2014), Theorem 2.9 (closed graph), §2.2, p. 75, with the conventions of §0.3, p. 21 (complex inner products) and §0.5, p. 27 (operators are linear), in the [author's version](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).

## Related topics

- [Open mapping theorem for Banach spaces](../open-mapping-theorem-banach.md)
- [Bounded inverse theorem](../bounded-inverse-theorem.md)
