# The actual residue algebra in a perfect-field Morava chart

Fix a prime p, a perfect field k of characteristic p, a formal group of finite height n>0 and its commutative Morava E realization. Choose a coefficient chart E*=W(k)[[u1,...,u_(n−1)]][u,u^(-1)] with |u|=−2 and the nonzero even regular parameters (p,u1,...,u_(n−1)). In this even-domain coefficient model, there exists a chosen unital E1 algebra kappa_E in Mod_E whose underlying module is the finite relative tensor of the cofibers E/p,E/u1,...,E/u_(n−1). Its coefficients are k[u,u^(-1)] in the displayed degrees, and its underlying E-module is finite cell. No K(n)-acyclic-class comparison or commutativity of kappa_E is asserted.

## Proof sketch

Apply the existing even-domain finite regular-quotient A-infinity theorem to these actual degree-zero parameters. It constructs algebra structures on the single-element cofibers and tensors them in Mod_E, supplying a genuine E1 E-algebra on that specified module quotient. Regularity computes its coefficients as E*/(p,u1,...,u_(n−1)), which the marked perfect-field deformation chart identifies with k[u,u^(-1)]. Each single quotient is a finite E-cell cofiber; forming the finite tensor iterates cofibers and remains finite E-cell. The degree+2 convention uses the inverse periodicity generator, rather than silently changing the chart. The required coefficient-domain and regular-parameter model is kept explicit and separate from the older Honda-only residue coefficient page.

## Depends on

- [morava e infinity realization](../../morava-theory-constructions/spectral-realizations-and-actions/morava-e-infinity-realization.md)
- [lubin tate deformation representability](../../../../../../RingTheory/formal-power-series/lubin-tate-deformation-representability.md)
- [even domain regular quotient a infinity structure](../../../../stable-homotopy-theory/spectral-structures-and-cohomology/spectral-algebra/structured-ring-spectra/even-domain-regular-quotient-a-infinity-structure.md)

## Expansion

Full perfect-field coefficient chart as an even domain with the stated nonzero regular parameter system. The hypotheses are explicit; use actual Witt/domain/formal-series and deformation chart inputs on admission. No Honda-only coefficient lemma discharges this general model.

## Sources

- P.Goerss and M.Hopkins, Moduli spaces of commutative ring spectra, in Structured Ring Spectra, Cambridge University Press2004,151–200. — [checked source](https://doi.org/10.1017/CBO9780511529955.009), §7, coefficient deformation chart equations7.1–7.2 over a perfect field; compare Behrens Theorem4.1/4.2 for the full perfect-field realization category.
- V.Angeltveit, Topological Hochschild homology and cohomology of A-infinity ring spectra, Geometry & Topology12(2008)987–1032. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/angeltveit2.pdf), Corollary3.2 and Remark3.8, single-element products and finite tensor constructions; finite regular quotient convention before Proposition3.6.
