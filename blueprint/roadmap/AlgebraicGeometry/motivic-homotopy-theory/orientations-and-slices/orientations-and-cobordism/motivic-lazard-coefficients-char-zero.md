# Lazard coefficients of MGL in characteristic zero

For a field $k$ of characteristic zero, the map from the Lazard ring classifying MGL’s
formal group law identifies $L_n\cong\pi_{2n,n}(\mathrm{MGL}_k)$ in every degree. This
statement is about a field, rather than arbitrary essentially smooth schemes.

## Proof sketch

Use the convergent MGL slice spectral sequence H^{p+2t,q+t}(k;Z) tensor L_t. At
(p,q)=(-2n,-n), only t=n gives the weight-zero coefficient term; negative weights and
the field p>q bound kill the other terms and the possible incoming/outgoing differential
terms. Completeness and exhaustion identify the edge isomorphism with the Lazard map.
This uses the published slice route rather than the corrected-only author proof of
Proposition 8.2.

## Depends on

- [The algebraic cobordism spectrum MGL](mgl-spectrum.md)
- [An orientation of a motivic ring spectrum](motivic-ring-orientation.md)
- [Lazard ring](../../../../Topology/algebraic-topology/complex-oriented-cohomology/lazard-ring.md)

## Proof depends on

- [Slices of MGL after inverting the characteristic exponent](../slice-filtrations/mgl-slice-computation.md)
- [Convergence of the Landweber motivic slice spectral sequence](../slice-filtrations/landweber-motivic-slice-convergence.md)
- [Motivic cohomology degree bounds over a field](../../motives-and-cohomology/motivic-cohomology-and-comparisons/motivic-cohomology-comparisons/field-motivic-cohomology-degree-bounds.md)

## Sources

- Hoyois, “From algebraic cobordism to motivic cohomology, ” Journal für die reine und angewandte Mathematik 702 (2015), 173–226 — [checked edition](https://arxiv.org/abs/1210.7182v5), Theorem 8.5, Theorem 8.12 and equation (8.14), c=1 over a characteristic-zero field.
- Mazza–Voevodsky–Weibel, Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2 (2006) — [checked edition](https://www.claymath.org/library/monographs/cmim02c.pdf), Vanishing Theorem 3.6 and coefficient-complex definition, printed pp.22–23.
- Pstrągowski, “Synthetic spectra and the cellular motivic category, ” Inventiones mathematicae 232 (2023), 553–681 — [checked edition](https://doi.org/10.1007/s00222-022-01173-2), v3 Theorem 7.4 verifies the same complex-field diagonal; published slice route used for all characteristic-zero fields.
