# Thom isomorphism for complex bundles

Let $E$ be a homotopy commutative ring spectrum with a complex orientation. For a rank $r$ complex vector bundle $V\to X$ over a finite CW complex, the Thom space is
$\operatorname{Th}(V)=D(V)/S(V)$, with the sphere bundle collapsed to the basepoint. A complex orientation of $E$ gives a Thom class
$u_V\in E^{2r}(D(V),S(V))$. For positive rank, on each disk fibre it restricts to the suspended unit in the cohomology of $(D^{2r},S^{2r-1})$.

The cup product with $u_V$ gives an isomorphism

$$
E^k(X)\xrightarrow{\;\;a\mapsto p^*a\smile u_V\;\;} E^{k+2r}(D(V),S(V))
   \cong \widetilde E^{k+2r}(\operatorname{Th}(V)),
$$

where $p:D(V)\to X$ is the projection. The class is natural under pullback and multiplicative for direct sums. Its pullback along the zero section is the Euler class, which agrees with the top Chern class $c_r^E(V)$ in positive rank. In rank zero the Thom class is the unit, with $\operatorname{Th}(0_X)=X_+$.

## Expansion

Identify the unit sphere bundle of the universal rank $r$ bundle over $BU(r)$ with a model of $BU(r-1)$ for $r>0$. Compute the restriction in $E$-cohomology and lift the universal top Chern class to the relative group. Check the fibre normalization and compatibility with direct sums, then obtain the Thom isomorphism over a finite CW complex by comparing the cohomology sequences for successive cells.

## Depends on

- [Complex orientation](complex-orientation.md)
- [Chern classes in a complex oriented theory](chern-classes.md)
- [CW complexes](../homotopy-theory/cw-complex.md)
- [Homotopy ring spectra](../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Thom space of a complex vector bundle](thom-space.md)

## Proof depends on

- [Classifying complex vector bundles](complex-vector-bundle-classification.md)

## Sources

- J. F. Adams, [*Stable Homotopy and Generalised Homology*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Adams-SHGH-latex2.pdf), Part II, §4, the Thom class construction and Thom isomorphism.
- Jacob Lurie, [*Complex Bordism*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture5.pdf), Lecture 5, Definition 2, Remark 4, and Proposition 6 with its consequences for Whitney sums and the trivial bundle.
