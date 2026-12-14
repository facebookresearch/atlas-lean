# Two unitaries for a bounded self-adjoint operator

On a complex Hilbert space every bounded linear operator is a complex linear combination of two bounded self-adjoint operators. Every bounded self-adjoint operator is in turn a linear combination of two unitary operators. In the second decomposition the two unitaries can be chosen to be adjoints of each other. Here $U$ is unitary when $U^*U=UU^*=I$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/bounded-linear-operator.md): the norm used in rescaling an operator is the supremum over the closed unit ball.

## Proof depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/hilbert-adjoint-operator.md): for a bounded $T$, set $B=(T+T^*)/2$ and $C=(T-T^*)/(2i)$. The conjugate-linear involution law gives $B^*=B$, $C^*=C$ and $T=B+iC$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): given a nonzero bounded self-adjoint $S$, put $X=S/\|S\|$. Its spectral resolution is real and supported in $[-1,1]$: for any real $|z|>1$, the series $-z^{-1}\sum_{n\ge0}(X/z)^n$ converges in operator norm and inverts $X-zI$. On this interval define $h(s)=s+i\sqrt{1-s^2}$. Then $|h|=1$ and $h+\bar h=2s$. The unital multiplicative calculus sends conjugation to the adjoint, so $U=h(X)=X+i(I-X^2)^{1/2}$ satisfies $U^*U=UU^*=I$ and $S=(\|S\|/2)(U+U^*)$. If $S=0$, zero coefficients and the identity unitary give the conclusion without dividing by a norm.

## Related topics

- [Russo–Dye theorem](../c-star-algebra-russo-dye.md): a norm-closed convex-hull assertion for the full unit ball, rather than this exact representation of a self-adjoint operator.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=180), AMS Graduate Studies in Mathematics 157 (2014), §6.3, Problem 6.7, printed p. 168. Both decompositions are posed as an exercise in Problem 6.7, whose hint uses the two conjugate unit-circle values over a scalar in $[-1,1]$.
