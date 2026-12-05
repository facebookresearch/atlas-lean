# The dualizing assembly norm

For a $U$-small Kan complex $S$ and $p:S\to *$, the generalized norm
$$
N_S:p_!(D_S\wedge -)\longrightarrow p_*
$$
is final among natural transformations $F\to p_*$ with $F:\mathrm{Sp}_U^S\to\mathrm{Sp}_U$
preserving $U$-small colimits. Its cofiber is the generalized Tate construction.
In particular, for a compact Lie group $G$ and any coherent $G$-spectrum $X$ it is
$N_{BG}(X):(D_{BG}\wedge X)_{hG}\to X^{hG}$. There are no connectivity,
prime-completion or finiteness assumptions on $X$. This is an additive
assembly transformation, not a genuine indexed multiplicative norm.

## Proof sketch

Put $\mathcal C=\mathrm{Sp}_U^S$. The spectra $s_!\mathbb S$ are compact in
$\mathcal C$ by adjunction with evaluation, and their shifts detect equivalences.
For $X\in\mathcal C$, take the colimit of $p_*\operatorname{cofib}(Y\to X)$ over
compact objects $Y$ over $X$. This is the Tate cofiber. Taking the fiber of the
cohomology map gives the colimit of the $p_*Y$ over the same category. This is
the exact colimit-preserving extension of $p_*$ on compact objects, so its map
to $p_*$ is final. To identify the extension, a colimit-preserving functor is
determined by its values on the family $s_!\mathbb S$ and has the form
$p_!(D\wedge -)$; the extension on that family has values
$p_*(s_!\mathbb S)=D_S(s)$. This uses compactness in the local-system category,
not merely finiteness of fibers.

In Klein's group model the map is constructed by evaluation: for an equivariant
function $x$ out of $EG_+$ and an input $e$, send $(x,e)$ to
$v\mapsto[x(v),e]$. Replacing $(x,e)$ by $(h\cdot_r x,he)$ leaves the orbit
class unchanged, and $x(gv)=gx(v)$ supplies first-action equivariance. With
the indicated replacements, this gives the map from derived orbits to derived
fixed points, using the balanced identification of the regular spectrum
smashed over $G_r$ with the input spectrum.

## Depends on

- [Spectra parametrized by a space](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [Pushforward of a parametrized spectrum](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)
- [The Spivak–Klein spectral local system](dualizing-local-system.md)

## Proof depends on

- [The smash product of spectra](../../smash-product-of-spectra.md)

## Expansion

Separate the compact-object extension, its kernel and the assembly map over
cohomology. To compare the coherent assembly construction with the point-set
evaluation map, exhibit the natural commuting square after stable symmetric-spectrum
localization, including the derived balanced smash and fixed points. Equivalences
of the source and target objects alone do not identify the transformations.

## Sources

- T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published source](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(i)–(v), p. 235; proof of (i)–(v), p. 237.
- J. R. Klein, *The dualizing spectrum of a topological group*, Mathematische Annalen 319 (2001), 421–456 — [published source](https://doi.org/10.1007/s002080100147), §3, Construction of the norm map and Remark 3.1, pp. 435–436.
