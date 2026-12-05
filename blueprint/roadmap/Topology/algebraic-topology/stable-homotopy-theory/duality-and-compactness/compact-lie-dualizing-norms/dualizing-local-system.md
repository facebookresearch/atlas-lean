# The Spivak–Klein spectral local system

Use the existing full spectral-local-system category Sp_U^S=Fun(S,Sp_U) and its adjoints p!⊣p*⊣p_*. For a U-small Kan complex S define D_S:S→Sp_U by D_S(s)=lim_(t in S) Sigma-infinity-plus Map_S(s,t), with the coherent transport provided by paths in the groupoid S. For S=BG this specializes to D_G=(Sigma-infinity-plus G)^h(G×1), retaining the commuting 1×G action. The underlying two-sided action on G is (g,h)x=gxh^(-1). The first action is used for the homotopy fixed points and the second is retained; D_G is a naive G-spectrum, not an assertion about a genuine-universe dual. Here BG is the infinity-groupoid of the topological group G, not the classifying groupoid of its underlying discrete group.

## Proof sketch

NS Theorem I.4.1(iv) and Definition I.4.2 identify the local system as the path-space kernel followed by suspension spectrum and cohomology. Klein defines the group case using the two commuting actions. Groupoid transport supplies the contravariant/ covariant path identifications; forgetting the remaining action would lose the needed duality data. Explicitly, transport along u:s→sprime sends a path gamma:s→t to gamma∘u^(-1); transport in t is postcomposition. Thus the group action is gxh^(-1), with first-factor fixed points and the second factor retained.

## Depends on

- [Spectra parametrized by a space](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [Pushforward of a parametrized spectrum](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)
- [Suspension spectra](../../suspension-spectra.md)

## Proof depends on

- [Limit in an infinity-category](../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)

## Expansion

Keep the actual selected symmetric-spectrum localization, derived smash/function objects, and coherent group actions. A finite-group norm, an ordinary group action on a set, or a space-valued Borel construction does not provide the spectral comparison. No new Lean proof, native credit or selected-model equivalence is asserted. Represent the path-kernel local system, the correct first/second-action convention, and its comparison with the selected derived fixed-point object. Retain the complete topological-group and strict/coherent spectral-action dictionary from the first original source scope, using the existing parametrized-spectrum definitions instead of creating a duplicate.

## Sources

- T. Nikolaus and P. Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [published source](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iv), Definition I.4.2 and following group formula, pp27–29.
- J. R. Klein, The dualizing spectrum of a topological group, Mathematische Annalen 319 (2001), 421–456 — [published source](https://doi.org/10.1007/s002080100147), Definition of D_G and two-sided action, p422; Section3, pp435–436.
