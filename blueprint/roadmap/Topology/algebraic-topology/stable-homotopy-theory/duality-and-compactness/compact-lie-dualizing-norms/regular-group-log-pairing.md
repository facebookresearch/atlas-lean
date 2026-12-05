# The equivariant logarithm duality pairing of a compact Lie group

Let G be a classical compact Lie group: a finite-dimensional real Hausdorff smooth group, hence of finite CW type. Choose an Ad-invariant inner product on its Lie algebra and a sufficiently small invariant disk on which exp is an embedding. Collapsing the complement gives log:G+→S^Ad_G. The pairing (x,y)↦log(x^(-1)y) gives, after stabilization and derived adjunction, an equivalence Sigma-infinity G+→F(Sigma-infinity G+,S^Ad_G) of naive (G×G)-spectra. Both copies of G+ have action (g,h)x=gxh^(-1); the sphere has trivial first action and adjoint second action. The assertion is stable, not an unstable equivalence of mapping spaces.

## Proof sketch

Compactness permits an Ad-invariant metric and a small invariant exponential disk. Conjugation commutes with exp, so the pairing is equivariant. Left translation trivializes TG and identifies this pairing with the tangential Atiyah-duality map used in Klein Theorem10.1. Its underlying stabilized adjoint is an equivalence. An equivalence of coherent naive-action spectra is detected on the underlying spectrum, so equivariance plus that duality yields the two-sided equivalence. The existing genuine orbit-duality theorem is related; no universe-embedding condition from that different theorem is silently omitted.

## Depends on

- [Spectra parametrized by a space](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [Pushforward of a parametrized spectrum](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)
- [Suspension spectra](../../suspension-spectra.md)
- [The derived function spectrum](../function-spectrum.md)
- [Lie group](../../../../../Geometry/differential-topology/lie-group.md)

## Proof depends on

- [The smash–function-spectrum adjunction](../../spectrum-models-and-adjunctions/smash-function-adjunction.md)

## Expansion

Keep the actual selected symmetric-spectrum localization, derived smash/function objects, and coherent group actions. A finite-group norm, an ordinary group action on a set, or a space-valued Borel construction does not provide the spectral comparison. No new Lean proof, native credit or selected-model equivalence is asserted. Build the classical compact Lie hypotheses, invariant exponential collapse, tangent framing and equivariant derived adjoint in the chosen model. The published proof heading and fixed-action prose contain typographical inconsistencies; retain the defining first/second-action formula. Retain the actual logarithm-pairing-to-tangential-Atiyah identification as a proof obligation. A chosen-universe genuine Atiyah theorem may be used only after its representation-embedding hypotheses and the actual comparison are supplied.

## Sources

- J. R. Klein, The dualizing spectrum of a topological group, Mathematische Annalen 319 (2001), 421–456 — [published source](https://doi.org/10.1007/s002080100147), Theorem10.1 p448 and its printed logarithm/tangential-duality proof p449.
