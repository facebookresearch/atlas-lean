# A commuting conjugation makes the two defect indices equal

Let $A$ be densely defined and symmetric on a separable complex Hilbert space. Let $C$ be a conjugation, that is, a conjugate-linear isometric involution. If $C D(A)\subseteq D(A)$ and $ACx=CAx$ for $x\in D(A)$, then $d_+(A)=d_-(A)$. The indices may be positive; the conclusion does not say that $A$ is essentially self-adjoint.

## Depends on

- [The adjoint of a partial linear map](../adjoint-of-a-partial-linear-map.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [A symmetric operator has a self-adjoint extension exactly when its defect indices agree](self-adjoint-extension-by-matching-defect-spaces.md): since $C^2=I$, the domain inclusion is equality. Conjugate linearity and commutation give $C(A+iI)x=(A-iI)Cx$. Thus $C$ exchanges the two shifted ranges, hence their orthogonal complements. It takes an orthonormal basis of one defect space onto an orthonormal basis of the other.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=103), second edition, AMS Graduate Studies in Mathematics 157, §2.6, definition (2.114), Theorem 2.29 and proof, p. 93.
