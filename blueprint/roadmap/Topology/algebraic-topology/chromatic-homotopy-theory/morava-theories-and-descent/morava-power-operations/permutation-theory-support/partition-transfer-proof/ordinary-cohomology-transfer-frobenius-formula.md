# Frobenius reciprocity for ordinary finite-cover cohomology transfer

Let E be a commutative (E∞) ring spectrum and G≤H finite. For the actual finite-cover transfer BG→BH, let \(\operatorname{res}:E^0BH\to E^0BG\) and \(\operatorname{tr}:E^0BG\to E^0BH\). Then \(x\,\operatorname{tr}(y)=\operatorname{tr}(\operatorname{res}(x)y)\) for all x,y. No prime-to-p index or finite-freeness hypothesis is needed.

## Proof sketch

Construct τ:E→V in the H-parametrized E-module category by the actual diagonal trace of the finite fiber. A natural endomorphism x of the tensor unit commutes with every map through the unit action, so \((x\otimes1_V)\tau=\tau x\) in this category. Compose with the cochain y:V→E. The preceding cochain-action identification turns the left expression into transfer of res(x)y and the right one into x·tr(y). Thus the full formula follows from base-parametrized naturality; it is not inferred from equality of underlying transfer degrees.

## Depends on

- [base cochains as parametrized unit endomorphisms](base-cochains-as-parametrized-unit-endomorphisms.md)
- [parametrized finite cover module transfer](parametrized-finite-cover-module-transfer.md)

## Sources

- M. Ando, A. J. Blumberg and D. Gepner, Parametrized spectra, multiplicative Thom spectra and the twisted Umkehr map, Geometry & Topology22(2018)3761–3825. — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/ABG22.pdf), §4.1, printedpp3783–3784, the fiberwise trace and Proposition4.3 transfer over the base; §3 parametrized right-module/cohomology model, printedpp3779–3782.
