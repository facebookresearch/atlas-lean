# The compact Lie norm is an equivalence on every induced spectrum

Let G be a classical compact Lie group and let W be any ordinary spectrum. For the induced coherent G-spectrum E=W smash Sigma-infinity G+, the actual dualizing norm N_G(E):(D_G smash E)_hG→E^hG is an equivalence. W may be nonconnective and unbounded; no prime-completion hypothesis is imposed. Consequently the generalized Tate cofiber vanishes on these induced spectra.

## Proof sketch

Smash the two-sided logarithm-duality equivalence with W. Since Sigma-infinity G+ is finite, reuse the existing full finite Spanier–Whitehead theorem to obtain the canonical equivariant comparison W smash F(G+,S^Ad_G)→F(G+,W smash S^Ad_G) for arbitrary W; no duplicate finite-spectrum theorem is added. Taking first-action homotopy fixed points gives E^hG≃D_G smash W≃(D_G smash E)_hG. Klein Corollary10.2 states that the resulting comparison is the actual norm up to homotopy. Its printed proof omits that final identification check; the chosen-model norm-identification proof therefore remains an explicit frontier. The full arbitrary-W theorem is settled by that published corollary.

## Depends on

- [Spectra parametrized by a space](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [Pushforward of a parametrized spectrum](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)
- [The dualizing assembly norm](assembly-norm.md)
- [Compact Lie dualizing spectra are adjoint representation spheres](adjoint-dualizing-comparison.md)

## Proof depends on

- [Spanier–Whitehead duality for finite spectra](../spanier-whitehead-duality.md)
- [The smash–function-spectrum adjunction](../../spectrum-models-and-adjunctions/smash-function-adjunction.md)

## An assembly proof through compact generators

Work in Sp_U and put C=Fun(BG,Sp_U). Let s:*→BG be the basepoint and write the actual assembly norm as N:F→p_*, with F(X)=p_!(D_BG smash X). Nikolaus–Scholze Theorem I.4.1(i)–(v) states that F preserves U-small colimits and that its Tate cofiber vanishes on compact objects of C. In particular, s_! sphere is compact.

The two-sided logarithm pairing and finite-spectrum duality give a coherent natural equivalence p_*s_!(W)≃S^Ad_G smash W for every W in Sp_U. This equivalence is used only to show that p_*s_! preserves colimits; it is not assumed to identify a map with the norm. The source F s_! also preserves colimits. Thus the cofiber of the actual natural transformation N s_! preserves colimits. It vanishes on the sphere, because the induced sphere is compact in C. The sphere and its suspensions generate Sp_U under stable U-small colimits, so this cofiber vanishes on every W. Consequently the actual assembly norm on s_!W is an equivalence for every ordinary spectrum W, including unbounded ones.

This route uses compactness in the entire local-system category and coherent naturality in W. It does not infer compactness from pointwise finite fibers or use Klein Corollary 10.2 to prove its own norm-identification step. The selected point-set action, coinduced fixed-point, tangential duality and assembly/norm comparisons remain the stated construction frontiers.

## Expansion

Keep the actual selected symmetric-spectrum localization, derived smash/function objects, and coherent group actions. A finite-group norm, an ordinary group action on a set, or a space-valued Borel construction does not provide the spectral comparison. No new Lean proof, native credit or selected-model equivalence is asserted. Represent the finite CW suspension spectrum of G, the full arbitrary-W tensor/function comparison with both actions, and the identification of the displayed equivalence with N_G. Reading the omitted-check sentence is not a formal proof of that identification.

## Sources

- J. R. Klein, The dualizing spectrum of a topological group, Mathematische Annalen 319 (2001), 421–456 — [published source](https://doi.org/10.1007/s002080100147), Corollary10.2 and proof, pp449–450.
- T. Nikolaus and P. Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [published source](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(vi), preceding paragraph citing Klein10.2, pp27–29.
