# Absolute smash vanishing implies relative tensor vanishing

For a commutative ring spectrum R and right/left R-modules X,Y, if X smash Y is zero as a derived spectrum, then X tensor_R Y is zero. This is an implication, not an equality of their Bousfield classes.

## Proof sketch

The derived relative tensor is computed by the two-sided module bar whose qth term is X smash R^(smash q) smash Y. Every term is zero when the absolute smash X smash Y is zero, so its realization is zero. Equivalently use derived extension along R smash R→R on the external tensor of the two module inputs. The actual module replacements/bar or extension model must be used; this is not a quotient of homotopy groups.

## Depends on

- [module spectra](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [relative smash of module spectra](../../../relative-smash-of-module-spectra.md)

## Expansion

Actual derived module bar or external-tensor/base-change computation. Use the source-correct relative tensor construction and module replacements; do not use bare coefficient tensors as the implication proof.

## Sources

- A.D.Elmendorf, I.Kriz, M.A.Mandell and J.P.May, Rings, Modules, and Algebras in Stable Homotopy Theory, AMS Surveys47(1997). — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), III3.10 pp.60–61 external/relative tensor compatibility; III4.1 pp.61–62 derived extension along an algebra map; III3.8 p.60 derived relative smash.
- M.Hovey, Some spectral sequences in Morava E-theory, earlier author proof companion1March2004. — [checked source](https://drewkh.folk.ntnu.no/hovey_ss.pdf), Lemma2.1 and full cell-module/extension proof, p.11; earlier companion distinguished from the published EKMM model inputs.
