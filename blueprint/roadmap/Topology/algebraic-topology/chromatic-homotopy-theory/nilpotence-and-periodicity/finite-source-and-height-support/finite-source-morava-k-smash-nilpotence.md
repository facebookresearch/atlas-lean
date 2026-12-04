# Morava theories detect finite-source arbitrary-target smash nilpotence

Fix a prime p. For a map \(f:F\to X\) from a finite spectrum to an arbitrary p-local spectrum, \(f^{\wedge r}\) is null for some positive r if and only if \(K(t)_*f=0\) for every \(t\in\{0,1,\ldots,\infty\}\). Here \(K(0)=H\mathbb Q\) and \(K(\infty)=H\mathbb F_p\).

## Proof sketch

Use Spanier–Whitehead duality to replace f by g:S→DF∧X. The same duality and the field Künneth comparison identify K(t)_*g with the homology matrix of f, so all tests still vanish. The all-height BP test makes a BP-smashed smash power of g null. The finite-source BP nilpotence theorem kills a further smash power. Duality returns the corresponding power of f. Conversely, field Künneth identifies the homology of f^∧r with the r-fold tensor of K(t)_*f, which cannot vanish when that map is nonzero. The infinity test is retained because X is arbitrary; no finite-target high-period argument is used.

## Depends on

- [finite spectra](../../../stable-homotopy-theory/finite-spectra.md)
- [morava k theory](../../morava-k-theory.md)
- [smash product of spectra](../../../stable-homotopy-theory/smash-product-of-spectra.md)

## Proof depends on

- [spanier whitehead duality](../../../stable-homotopy-theory/duality-and-compactness/spanier-whitehead-duality.md)
- [all height morava detection to bp](all-height-morava-detection-to-bp.md)
- [finite source bp smash nilpotence](finite-source-bp-smash-nilpotence.md)
- [Morava Künneth, including the HFp endpoint](../../morava-theories-and-descent/morava-theory-constructions/spectral-realizations-and-actions/morava-k-kunneth-isomorphism.md)

## Expansion

The actual prerequisites include the held general MU nilpotence proof and the spectral MU_(p)/BP splitting. This is a source-checked full theorem with those proof dependencies retained, not an automatic ready replacement for the finite-self-map theorem.

## Sources

- M. J. Hopkins and J. H. Smith, Nilpotence and stable homotopy theory II, Annals of Mathematics 148 (1998), 1–49. — [checked source](https://doi.org/10.2307/120991), Theorem 3(iii), printed p. 2 (inequalities 0≤n≤∞ visually checked); complete proof §2.1, printed pp. 15–17.
