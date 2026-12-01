# Johnson–Wilson theory

For $n\ge1$ the Johnson–Wilson theory $E(n)$ has coefficients

$$E(n)_*=\mathbb Z_{(p)}[v_1,\ldots,v_{n-1},v_n^{\pm1}].$$

The map from $BP_*$ kills $v_i$ for $i>n$ and inverts $v_n$. The coefficient algebra is Landweber exact: the sequence $p,v_1,\ldots,v_{n-1}$ is regular, and multiplication by $v_n$ on the next quotient is invertible. Hence base change of $BP_*X$ along $BP_*\to E(n)_*$ defines a homology theory. Put $E(0)=H\mathbb Q$.

The [Bousfield class calculation](johnson-wilson-bousfield-class.md) shows that its localization retains heights **at most** $n$. Inverting $v_n$ in this coefficient ring has not killed the lower generators or $p$; for example, $E(n)_*\otimes\mathbb Q$ is nonzero. The parentheses in $E(n)$ distinguish it from the completed deformation theory denoted by $E_n$.

## Depends on

- [The Brown–Peterson spectrum](../complex-oriented-cohomology/brown-peterson-spectrum.md)
- [Landweber exactness](../complex-oriented-cohomology/landweber-exactness.md)
- [Regular sequence](../../../RingTheory/local-rings/regular-sequence.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., §4.2, pp. 113–114, for the construction by inverting the last generator of the truncated Brown–Peterson spectrum and the base-change formula.
- Jacob Lurie, [*The Landweber Exact Functor Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture16.pdf), Lecture 16, and [*The Bousfield Classes of E(n) and K(n)*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture23.pdf), Lecture 23, for the Landweber-exact height calculation and the Bousfield class.
