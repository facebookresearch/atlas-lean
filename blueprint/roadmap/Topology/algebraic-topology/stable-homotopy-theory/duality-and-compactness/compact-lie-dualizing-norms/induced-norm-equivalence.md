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
- [The equivariant logarithm duality pairing of a compact Lie group](regular-group-log-pairing.md)
- [Stable homotopy groups](../../stable-homotopy-groups.md)

## An assembly proof through compact generators

Work in $\mathrm{Sp}_U$ and put $\mathcal C=\operatorname{Fun}(BG,\mathrm{Sp}_U)$. Let $s:*\to BG$ be the basepoint and write the assembly norm as $N:F\to p_*$, where $F(X)=p_!(D_{BG}\wedge X)$. By Nikolaus–Scholze, Theorem I.4.1(i), $s_!\mathbb S$ is compact in $\mathcal C$. Parts (ii)–(v) identify $F$ as a colimit-preserving functor and give vanishing of the Tate cofiber on compact objects.

The two-sided logarithm pairing and finite-spectrum duality give a coherent natural equivalence $p_*s_!(W)\simeq S_G^{\mathrm{Ad}}\wedge W$. Thus $p_*s_!$ preserves colimits, independently of any identification of this equivalence with the norm. The source $Fs_!$ also preserves colimits. The cofiber of $Ns_!$ is therefore exact and colimit preserving, and vanishes on $\mathbb S$ since $s_!\mathbb S$ is compact in $\mathcal C$.

The shifted spheres generate $\mathrm{Sp}_U$ under stable $U$-small colimits: this is the point case of the generator argument in the proof of Theorem I.4.1(i), where maps out of the shifted sphere compute the stable homotopy groups that detect equivalences. Exactness gives vanishing on all shifts of $\mathbb S$, and colimit preservation gives vanishing on every $W$. Consequently the assembly norm on $s_!W$ is an equivalence for arbitrary $W$, including unbounded spectra.

Compactness here is in the whole local-system category rather than pointwise. The chosen-model comparison needs the derived spectral action, coinduction, the two-sided tangential-duality equivalence, and compatibility with the assembly norm.

## Expansion

Keep the actual selected symmetric-spectrum localization, derived smash/function objects, and coherent group actions. A finite-group norm, an ordinary group action on a set, or a space-valued Borel construction does not provide the spectral comparison. No new Lean proof, native credit or selected-model equivalence is asserted. Represent the finite CW suspension spectrum of G, the full arbitrary-W tensor/function comparison with both actions, and the identification of the displayed equivalence with N_G. Reading the omitted-check sentence is not a formal proof of that identification.

## Sources

- J. R. Klein, The dualizing spectrum of a topological group, Mathematische Annalen 319 (2001), 421–456 — [published source](https://doi.org/10.1007/s002080100147), Corollary10.2 and proof, pp449–450.
- T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published source](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(i)–(vi) and the following identification of $s_!$ with induction, pp. 235–236.

For generation by the shifted spheres, specialize the first paragraph of the proof of Theorem I.4.1 (p. 237) to the point.
