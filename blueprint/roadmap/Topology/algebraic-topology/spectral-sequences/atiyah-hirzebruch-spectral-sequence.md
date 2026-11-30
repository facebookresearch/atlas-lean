# Atiyah–Hirzebruch spectral sequence

Let $T$ be a spectrum representing a generalized theory and $X$ a finite CW complex. Filter $X$ by its skeleta and apply the long exact sequences in the theory. The pointed cofibers $X^s_+/X^{s-1}_+$ are wedges of spheres, one $S^s$ for each $s$-cell. Here $X^{-1}=\varnothing$ and $+$ adjoins a disjoint basepoint, so the formula includes degree zero. Suspension identifies the contribution of a cell with a coefficient group of the theory. The first differential is the ordinary cellular differential with those coefficients.

The resulting second pages, with constant coefficients given by the theory at a point, are

$$
E_2^{s,t}=H^s(X;T^t(\mathrm{pt}))\quad\Longrightarrow\quad T^{s+t}(X),
\qquad
E^2_{s,t}=H_s(X;T_t(\mathrm{pt}))\quad\Longrightarrow\quad T_{s+t}(X).
$$

The finite skeletal filtration gives the associated graded of the abutment, even if the coefficient groups are nonzero in arbitrarily many degrees. For ordinary integral cohomology the coefficient group is concentrated in degree zero, so only one row is present and no higher differential can occur. A generalized theory can have several nonzero rows, and collapse still leaves open the possibility of extensions.

Serre and Atiyah–Hirzebruch both use a skeletal filtration. In the Atiyah–Hirzebruch sequence the coefficients are supplied by a generalized theory of a point. In the Serre sequence they are the homology or cohomology of the fibres, with the base’s possible monodromy action.

## Depends on

- [Generalized homology represented by a spectrum](../stable-homotopy-theory/generalized-homology.md)
- [Convergence and extensions](convergence-and-extensions.md): a finite skeletal filtration identifies the graded pieces and isolates the extension problem.
- [Spectra](../stable-homotopy-theory/spectra.md): a representing spectrum supplies the coefficient groups in all degrees.
- [Generalized cohomology](../stable-homotopy-theory/generalized-cohomology.md): the theory supplies the abutment and the coefficients of the second page.
- [CW complexes](../homotopy-and-cw-complexes/cw-complex.md): the skeleta give a finite filtration by cellular stages.
- [Singular homology](../singular-homology/README.md): ordinary homology gives the homological second page.
- [Singular cohomology](../singular-cohomology-coefficients.md): ordinary cohomology gives the cohomological second page.

## Proof depends on

- [Exact couples](exact-couples.md): the long exact sequences of skeletal pairs produce the pages and connecting homomorphisms.

## Sources

- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, “General Homology Theories,” for the Atiyah–Hirzebruch special case and its cohomology analogue.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.014), second edition, “More Spectral Sequences in Topology.”
