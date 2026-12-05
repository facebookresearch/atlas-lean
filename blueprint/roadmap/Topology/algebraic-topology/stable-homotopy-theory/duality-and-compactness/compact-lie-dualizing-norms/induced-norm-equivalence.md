# The compact Lie norm is an equivalence on every induced spectrum

Let $G$ be a compact Lie group and let $W$ be any unequivariant spectrum.
For the induced coherent $G$-spectrum $E=W\wedge\Sigma^\infty_+G$, the
dualizing norm $N_G(E):(D_G\wedge E)_{hG}\to E^{hG}$ is an equivalence.
Thus the generalized Tate cofiber vanishes on these induced objects. There
is no boundedness, connectivity or prime-completion assumption on $W$.

## Proof sketch

Smash the two-sided logarithm duality equivalence with $W$. Since
$\Sigma^\infty_+G$ is finite, finite Spanier–Whitehead duality gives the
natural comparison from $W\wedge F(\Sigma^\infty_+G,S^{\operatorname{Ad}_G})$
to $F(\Sigma^\infty_+G,W\wedge S^{\operatorname{Ad}_G})$ for every $W$.
The comparison preserves the two actions, with trivial action on $W$.
First-action homotopy fixed points of the resulting coinduced model
identify $E^{hG}$ with $S^{\operatorname{Ad}_G}\wedge W$ on underlying
spectra. The norm domain identifies with $D_G\wedge W$ by the balanced
regular action: on the diagonal action the shear sends $[d,w,g]$ to
$(g^{-1}d,w)$. Klein's Corollary 10.2 asserts that these identifications
give its norm up to homotopy; its printed proof does not give the final
homotopy calculation. Nikolaus–Scholze invoke the corollary for the vanishing
of the generalized Tate construction on all induced objects.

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

Separate the arbitrary-spectrum smash/function comparison, the derived
coinduced fixed points, and identification of the actual norm. In a point-set
comparison, identify the transformation built by evaluation and derived
balanced smash with the assembly transformation, not just the equivalent
domain and target. The norm to be compared is the natural transformation
on all induced spectra.

## Sources

- J. R. Klein, The dualizing spectrum of a topological group, Mathematische Annalen 319 (2001), 421–456 — [published source](https://doi.org/10.1007/s002080100147), Corollary10.2 and proof, pp449–450.
- T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published source](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(i)–(vi) and the following identification of $s_!$ with induction, pp. 235–236.

For generation by the shifted spheres, specialize the first paragraph of the proof of Theorem I.4.1 (p. 237) to the point.
