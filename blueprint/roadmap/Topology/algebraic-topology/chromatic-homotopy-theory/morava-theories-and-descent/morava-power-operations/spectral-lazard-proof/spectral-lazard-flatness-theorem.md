# Flat module spectra are filtered finite-free colimits

For a commutative ring spectrum $R$ and an $R$-module $N$, the following conditions are equivalent:

1. The graded $\pi_*R$-module $\pi_*N$ is flat.
2. Every map from a perfect $R$-module to $N$ factors through a finite free $R$-module, with the composite homotopic to that map.
3. The module $N$ is a filtered infinity-categorical colimit of finite free $R$-module spectra.

The equivalence imposes no connectivity or boundedness hypothesis. This is the commutative specialization of the spectral Lazard theorem for associative ring spectra.

## Proof sketch

The flat tensor formula and perfect duality give finite-free factorization. The cofinal finite-free slice gives the filtered colimit. Conversely, homotopy groups commute with filtered colimits in $\operatorname{Mod}_R$. A filtered colimit of finite free module spectra therefore has coefficient homotopy equal to a filtered colimit of free graded modules, which is flat.

## Depends on

- [finite free ring module spectrum](finite-free-ring-module-spectrum.md)
- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [module spectra](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [graded module over commutative base](../../../../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)
- [graded module balanced tensor](../../../../../../Algebra/modules/graded-module-constructions/graded-module-balanced-tensor.md)

## Proof depends on

- [perfect map finite free factorization](perfect-map-finite-free-factorization.md)
- [flat canonical free slice cofinality](flat-canonical-free-slice-cofinality.md)

## Expansion

Prove that homotopy groups commute with filtered infinity-categorical colimits in the module-spectrum model and that filtered colimits of flat graded modules are flat.

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem2.9 and all three implications, pp.2072–2074; Remark2.11 p.2074 distinguishes coefficient-flatness from connective flatness.
