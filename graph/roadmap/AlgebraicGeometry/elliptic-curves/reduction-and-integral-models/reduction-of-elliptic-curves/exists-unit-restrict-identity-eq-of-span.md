# Coefficients at pole orders two and three under a change of local parameter

Let `M` be
an abstract integral Weierstrass model over a discrete valuation ring `R`, `A` the local ring of
its total space at the reduction `ε(s)` of the identity section and `ε^* : A → R` the restriction
along the identity section (`restrictIdentity`). Let `t, t' ∈ A` both generate the ideal `ker ε^*`
of the identity section, and let `x, y` be elements of the fraction field of `A` with `t² x = a`,
`t³ y = b`, `t'² x = a'` and `t'³ y = b'` for some `a, b, a', b' ∈ A`. Then there is a unit `c` of
`A` with `t' = c t`; its value `u = ε^* c` is a unit of `R`; and the coefficients at pole orders two
and three satisfy `ε^* a' = u² ε^* a` and `ε^* b' = u³ ε^* b`.

The source takes `A` to be a local ring of the smooth locus along `ε` and these coefficients to be
units; neither is needed here. That `A` is a domain comes from the normality of the model.

## Sources

- B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015), <http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, proof of Corollary 2.9, p. 5: "The pair `(v, v')` is well-defined up to the transformation `(v, v') ↦ (u² v, u³ v')` for `u ∈ R^×`, due to possible changes in the choice of `t`".
