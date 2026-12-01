# Chern classes in a complex oriented theory

Let $E$ be a homotopy commutative ring spectrum with a complex orientation, and let $V$ be a rank $r>0$ complex vector bundle over a finite CW complex $X$. The projective bundle theorem defines the classes $c_i^E(V)\in E^{2i}(X)$ for $0\leq i\leq r$, with $c_0^E(V)=1$. In the convention where $\mathbb P(V)$ parametrizes lines and $x$ is the first Chern class of the tautological line, they are the coefficients of the relation

$$
x^r-p^*c_1^E(V)x^{r-1}+\cdots+(-1)^rp^*c_r^E(V)=0.
$$

The relation is unique because $1,x,\ldots,x^{r-1}$ is a basis over the base.

On a splitting space the classes are elementary symmetric polynomials in the first Chern classes of the line subquotients. Injectivity of pullback gives the Whitney sum formula $c_t^E(V\oplus W)=c_t^E(V)c_t^E(W)$ on the original base, where $c_t^E$ is the total Chern polynomial.

## Depends on

- [Complex orientation](complex-orientation.md)
- [Homotopy ring spectra](../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Projective bundle theorem](projective-bundle-theorem.md)

## Sources

- R. M. Switzer, [*Algebraic Topology—Homotopy and Homology*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/switzer.pdf), Theorem 16.2 and its proof.
