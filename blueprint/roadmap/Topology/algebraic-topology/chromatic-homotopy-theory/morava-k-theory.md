# Morava K-theory

For $n\ge1$, Morava $K$-theory $K(n)$ is the height-$n$ field theory with

$$K(n)_*=\mathbb F_p[v_n^{\pm1}],\qquad |v_n|=2(p^n-1).$$

In this coefficient map from $BP_*$, $p$ and the other $v_i$ vanish. The usual $K(n)$ spectrum realizes this theory; the coefficient quotient alone is not an application of Landweber exactness, since $p$ acts by zero. At height zero use $K(0)=H\mathbb Q$.

The coefficient ring is a *graded* field: every nonzero homogeneous element is invertible. Consequently the external product gives a Künneth isomorphism

$$K(n)_*(X\wedge Y)\cong K(n)_*X\otimes_{K(n)_*}K(n)_*Y.$$

In particular, smashing two spectra with nonzero $K(n)$-homology leaves nonzero $K(n)$-homology. Vanishing at a given height is a useful test even when the stable homotopy groups are hard to compute.

## Depends on

- [Height of a formal group law](../complex-oriented-cohomology/formal-group-height.md)
- [The Brown–Peterson spectrum](brown-peterson-spectrum.md)

## Sources

- Jacob Lurie, [*Morava E-Theory and Morava K-Theory*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture22.pdf), Lecture 22, and [*Uniqueness of Morava K-Theory*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture24.pdf), Lecture 24.
