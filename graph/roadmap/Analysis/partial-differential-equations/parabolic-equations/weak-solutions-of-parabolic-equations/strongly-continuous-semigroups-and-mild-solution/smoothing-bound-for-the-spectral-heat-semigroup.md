# Smoothing bound for the spectral heat semigroup

Suppose $A$ is a nonpositive self-adjoint operator on a complex Hilbert space $H$, and write $T(t)=e^{tA}$ for its heat semigroup. Here $A^m$ means the $m$-fold composition on its natural domain, with $A^0=I$. For every $v\in H$ and $t>0$,

$$
T(t)v\in\bigcap_{m=0}^{\infty}D(A^m).
$$

For each positive integer $k$ the operator $A^kT(t)$ on $H$ satisfies

$$
\|A^k T(t)\|_{\mathrm{op}}\le \left(\frac{k}{e\,t}\right)^k.
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Heat evolution for a nonpositive self-adjoint operator](spectral-heat-evolution.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Norm bound for multiplication operators on L²](../../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-le.md)
- [Mul exp neg lt exp neg one](../../../../special-functions/elementary-transcendental-functions/maximum-of-x-e-x-and-small-argument-asymptotics/mul-exp-neg-lt-exp-neg-one.md)

## Expansion

Attach the nonpositive spectral-multiplier representation used to identify the bounded multiplier for the operator powers in Driver’s proof of (44.10) (Theorem 44.13, p. 939).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 44, Theorem 44.13, item 2 and equation (44.10), printed p. 939 (hypotheses on p. 938); the maximum of the scalar multiplier is computed at the end of the proof on p. 939.
