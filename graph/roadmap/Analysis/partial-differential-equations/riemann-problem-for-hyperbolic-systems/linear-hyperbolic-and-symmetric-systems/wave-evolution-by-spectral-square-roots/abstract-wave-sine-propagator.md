# Sine propagator for an abstract wave equation

Let $A$ be a nonpositive self-adjoint operator on a complex Hilbert space $H$, and let $B=\sqrt{-A}$, the nonnegative self-adjoint square root of $-A$. For $s\in\mathbb R$, the wave sine propagator $S_A(s)$ is the spectral function $q_s(B)$, where

$$
q_s(r)=
\begin{cases}
\sin(sr)/r,&r>0,\\
s,&r=0.
\end{cases}
$$

Thus $\sin(sB)/B$ denotes a bounded spectral multiplier, not multiplication by an inverse of $B$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the square root $\sqrt{-A}$ and bounded Borel functions of it.
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 46, Theorem 46.1, equation (46.2), and the notation for the square root immediately after (46.3), printed p. 967; the same sine operator occurs in §46.2, Theorem 46.5, p. 971.
