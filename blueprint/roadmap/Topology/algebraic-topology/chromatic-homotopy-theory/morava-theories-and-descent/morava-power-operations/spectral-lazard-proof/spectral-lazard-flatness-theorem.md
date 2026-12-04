# Flat module spectra are filtered finite-free colimits

For an associative unital ($E_1$) ring spectrum $R$ and a right $R$-module spectrum $N$, the following are equivalent:

1. The graded right $\pi_*R$-module $\pi_*N$ is flat: $\pi_*N\otimes_{\pi_*R}-$ is exact on graded left modules.
2. Every map from a perfect right $R$-module to $N$ factors through a finite free right $R$-module, with the composite homotopic to that map.
3. The module $N$ is a filtered infinity-categorical colimit of finite free right $R$-module spectra.

No commutativity, connectivity or boundedness hypothesis is imposed. This is the spectral Lazard characterization for right modules; the proof below uses the given right and left actions directly. The commutative Morava $E$ case is a specialization.

## Proof sketch

The right/left coefficient tensor formula and perfect duality give finite-free factorization. The cofinal finite-free slice gives the filtered colimit. Conversely, homotopy groups commute with filtered colimits of right module spectra. The coefficients of a filtered finite-free colimit are therefore a filtered colimit of free graded right $\pi_*R$-modules and are flat. The proof is in the derived infinity-category throughout, with the actual graded right/left tensor convention.

## Depends on

- [finite free ring module spectrum](finite-free-ring-module-spectrum.md)
- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [module spectra](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [graded right module over associative algebra](../../../../../../Algebra/modules/graded-module-constructions/graded-right-module-over-associative-algebra.md)
- [graded right left balanced tensor](../../../../../../Algebra/modules/graded-module-constructions/graded-right-left-balanced-tensor.md)

## Proof depends on

- [perfect map finite free factorization](perfect-map-finite-free-factorization.md)
- [flat canonical free slice cofinality](flat-canonical-free-slice-cofinality.md)

## Expansion

Prove that homotopy groups commute with filtered infinity-categorical colimits in the generic right-module-spectrum model, and that filtered colimits of flat graded right modules over an associative graded ring are flat. The generic right/left balanced tensor construction and its exactness remain required.

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked source](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem2.9 and its three implications, pp.2072–2074; Remark2.11 p.2074 distinguishes coefficient-flatness from connective flatness. The proof here is the direct right-module version.
