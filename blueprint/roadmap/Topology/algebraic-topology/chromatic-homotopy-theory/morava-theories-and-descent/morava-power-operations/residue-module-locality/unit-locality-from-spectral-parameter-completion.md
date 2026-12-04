# Spectral parameter completion proves residue-locality of the unit

Assume R has even coefficients, a degree-zero ideal I=(x1,...,x_r) with r≥1, and every positive power list (x1^s,...,x_r^s) is regular on pi_*R. Assume also each coefficient degree is complete and separated for I-adic topology. Then the actual unit map R→Lambda_I R is an equivalence, so R is local for relative K-homology. For Morava E this applies only after the full perfect-field parameter/periodic coefficient chart has been represented; no ordinary K(n)-class comparison is asserted here.

## Proof sketch

The actual spectral completion theorem identifies Lambda_I R with holim K_s. Regularity computes pi_*K_s=pi_*R/(x1^s,...,x_r^s) through the module cofiber triangles. The quotient transitions are surjective in each degree, so Milnor lim1 is zero. The regular-power ideals J_s are cofinal with I powers: J_s⊆I^s and I^(r s)⊆J_s by the parameter-monomial pigeonhole argument. Therefore the homotopy inverse limit is the given degreewise completion of pi_*R. The unit map is its canonical completion map, hence an isomorphism on all homotopy groups and an equivalence of R-modules. This proves locality using an actual spectral localization construction, not coefficient completeness alone. The new coefficient-chart suppliers prove the full positive-power regularity and the degreewise completeness hypotheses for every perfect-field Morava chart with the specified period and parameters. Their conclusion is algebraic; the actual spectral residue-completion formula and module model remain the proof that this completion map is a spectrum equivalence.

## Depends on

- [spectral residue completion formula](spectral-residue-completion-formula.md)

## Proof depends on

- [ideal power monomial pigeonhole](../completion-continuity-proof/ideal-power-monomial-pigeonhole.md)
- [milnor exact sequence of a tower](../../../../stable-homotopy-theory/milnor-exact-sequence-of-a-tower.md)
- [morava parameter positive power regularity](../residue-morava-class-comparison/coefficient-coordinate-matching/morava-parameter-positive-power-regularity.md)
- [periodic coefficient degreewise adic completeness](../residue-morava-class-comparison/coefficient-coordinate-matching/periodic-coefficient-degreewise-adic-completeness.md)

## Expansion

Actual general perfect-field spectral coefficient chart and spectral residue-completion model. The full positive-power and degreewise algebraic hypotheses now have source suppliers. Preserve the actual structured ring/module and spectral-completion prerequisites; no ordinary K(n)-class bridge is discharged.

## Sources

- T.Barthel, D.Heard and G.Valenzuela, Local duality in algebra and topology, Advances in Mathematics335(2018)563–663, DOI10.1016/j.aim.2018.07.017; checked authorv3 of31July2018. — [checked source](https://arxiv.org/pdf/1511.03526v3), Theorem3.7(3) p.20, corrected spectral formula; apply the actual cofiber coefficient computation and Milnor sequence as displayed.
