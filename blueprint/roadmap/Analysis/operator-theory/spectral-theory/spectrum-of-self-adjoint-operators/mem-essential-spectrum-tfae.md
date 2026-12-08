# Singular sequences and the essential spectrum

For a bounded self-adjoint operator
`T` on an arbitrary complex Hilbert space, the following are equivalent: membership in the
spectrum of its class modulo compact operators; existence of unit approximate eigenvectors
converging weakly to zero; existence of unit approximate eigenvectors with no norm-convergent
subsequence; and membership in the spectrum excluding isolated eigenvalues with
finite-dimensional eigenspaces. No separability or infinite-dimensionality is assumed.

The sequence conditions refine the unit-vector criterion in
`MathlibExt.Analysis.InnerProductSpace.NormalApproximateSpectrum.IsApproximateEigenvalue`:
normalization, residual convergence, and the additional condition concern the same sequence.
Weak convergence is tested by scalar products with every fixed vector. Isolation is relative
to the spectrum, and subsequences are indexed by strictly increasing maps.

## Sources

- Frédéric Paulin, *Compléments de théorie spectrale et d'analyse harmonique* (2018–2019), §1.6, Proposition 1.48 and Lemma 1.49, pp. 58–60, and E.42(3–4), p. 143, with its solution, pp. 179–180, for the sequence criteria and discrete spectrum. For the identification with the quotient by compact operators, see Yuguang Bai, *Fredholm Operators and Atkinson's Theorem*, Proposition 1 and Theorem 3, which give a two-sided inverse modulo compact operators on arbitrary Hilbert spaces; see also Fillmore–Stampfli–Williams, *On the essential numerical range, the essential spectrum, and a problem of Halmos*, §1, Corollary 1, p. 181, under their separability hypothesis.
