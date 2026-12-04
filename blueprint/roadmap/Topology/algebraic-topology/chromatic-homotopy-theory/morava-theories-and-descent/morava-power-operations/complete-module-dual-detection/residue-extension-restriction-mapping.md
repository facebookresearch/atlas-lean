# Extension to the residue algebra has the actual mapping adjunction

For the actual algebra map R→K and a right R-module X, extension gives a right K-module X tensor_R K. There is a natural equivalence of spectra Map_K(X tensor_R K,K)≃Map_R(X,K). The mapping spectra are not silently assigned an R- or K-module structure.

## Proof sketch

The actual right-module extension functor X↦X tensor_R K is left adjoint to restriction along R→K. Its bimodule coequalizer and function equalizer give the spectrum-valued mapping comparison with the displayed tensor order. The published left-module statement can equivalently be used on the opposite algebras; no signless identification of graded opposite coefficients is made. Apply the derived enriched adjunction with target the right regular K-module. This uses the coherent E1 algebra structure on K, independently of the coefficient-field assertion.

## Depends on

- [residue local module datum](residue-local-module-datum.md)

## Expansion

Actual coherent residue-algebra map and enriched derived extension/restriction tensor/function adjunction. The proper typed algebra map is required. A mere module quotient or coefficient-field statement cannot be used in its place.

## Sources

- A.D.Elmendorf, I.Kriz, M.A.Mandell and J.P.May, Rings, Modules, and Algebras in Stable Homotopy Theory, AMS Surveys47(1997). — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), PropositionIII4.1 and its proof, pp.61–62, derived extension/restriction adjunction for maps of S-algebras; underlying enriched tensor/function version. The right-module form fixes tensor order X tensor_R K.
