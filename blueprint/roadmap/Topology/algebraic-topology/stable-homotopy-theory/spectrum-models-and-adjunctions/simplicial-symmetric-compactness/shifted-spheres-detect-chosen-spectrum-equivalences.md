# Shifted spheres detect chosen-spectrum equivalences

Let $f:X\to Y$ be a map in the Hovey–Shipley–Smith stable localization.
Then $f$ is an equivalence if and only if the induced homomorphism

$$
[\Sigma^k\mathbb S,X]\longrightarrow[\Sigma^k\mathbb S,Y]
$$

is an isomorphism for every $k\in\mathbb Z$. Here the brackets denote
maps in the homotopy category of the stable localization, so the groups
are the derived stable homotopy groups.

## Proof sketch

The equivalence with $\mathrm{Sp}$ obtained by derived realization and
orthogonal prolongation sends the localized sphere unit to the sphere
of $\mathrm{Sp}$. It preserves suspension and homotopy-category maps,
so the homomorphism induced by $f$ is identified with the corresponding
map on $\pi_k$ in $\mathrm{Sp}$. Nikolaus–Scholze identify the stable
homotopy groups of an orthogonal representative with these groups of
the associated spectrum. Lurie's Remark 1.4.3.8 says that the transported
map is an equivalence exactly when it is an isomorphism on all these
groups.

## Depends on

- [The category of spectra](../../spectra.md)
- [Sphere spectrum](../../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)

## Proof depends on

- [The chosen symmetric-spectrum localization is stable](chosen-symmetric-spectrum-localization-is-stable.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-groups.md)

## Expansion

Identify the maps from each integer shift of the localized sphere with the
stable homotopy groups under the unit-preserving comparison, naturally in
the target and its maps.

## Sources

- J. Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Remark 1.4.3.8, p. 153, for the all-degree equivalence test in spectra.
- T. Nikolaus and P. Scholze, [*On topological cyclic homology*](https://doi.org/10.1007/s11511-018-0167-8), *Acta Math.* **221** (2018), 203–409, §II.2, Definition II.2.1(2)–(3) and the paragraph following it (checked author version arXiv:1707.01799v2, p. 37), for stable homotopy groups and their correspondence under orthogonal localization.
