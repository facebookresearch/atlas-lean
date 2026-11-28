# The image of the disc under a normalized univalent function has spherical area at least half the sphere

This settles [Minimal spherical area of the image of a univalent function](minimal-spherical-area-of-univalent-imag.md) in the affirmative: its statement holds.

Dufresnoy's lemma, stated with its equality case as Yamashita's Lemma (2.1)-(2.2),
gives `f^#(0)² ≤ β / (π - β)` (sphere of area `π`) for meromorphic `f` on `𝔻` with image of
spherical area at most `β < π`, with equality only for Möbius maps onto a spherical cap. For `f ∈
S`, `f^#(0) = 1`, so the image covers at least half the sphere.

Equality case. If the image covers exactly half the sphere, equality holds in the lemma, so `f(𝔻)`
is a spherical cap of half the sphere, a hemisphere. It does not contain `∞`, as `f` is
holomorphic, and it is not a half-plane, whose boundary line would have to pass through
`0 = f(0)`. So `f(𝔻)` is a disc `|w - a| < R` bounded by a great circle, that is `R² = 1 + |a|²`
(great circles are the circles invariant under the antipodal map `w ↦ -1/w̄`). Then
`g(z) = (f(z) - a)/R` maps `𝔻` onto `𝔻` with `c = g(0) = -a/R`. Composing with the
[disc automorphism](../unit-disc-automorphisms.md) `φ(w) = (w - c)/(1 - c̄ w)` gives `h = φ ∘ g`
with `h(0) = 0` and `h'(0) = g'(0)/(1 - |c|²)`, so Schwarz's lemma `|h'(0)| ≤ 1` gives
`1 = |f'(0)| = R |g'(0)| ≤ R (1 - |a|²/R²) = (R² - |a|²)/R = 1/R` (the case `z = 0` of
[the Schwarz–Pick lemma](../schwarz-pick-lemma/schwarz-pick.md)). Hence `R ≤ 1`, and with
`R² = 1 + |a|²` this forces `a = 0` and `R = 1`. So `f` maps `𝔻` onto `𝔻` with `f(0) = 0` and
`f'(0) = 1`, and Schwarz's lemma gives `f(z) = z`.

## Sources

- W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary Edition (2019), arXiv:1809.07200, Problem 6.78 (Y. Avci); resolution: J. Dufresnoy, Sur l'aire sphérique décrite par les valeurs d'une fonction méromorphe, Bull. Sci. Math. 65 (1941), 214-219; S. Yamashita, Spherical derivative of meromorphic function with image of finite spherical area, J. Inequal. Appl. 5 (2000), 191-199, Yamashita's Lemma (2.1)-(2.2) (Dufresnoy's lemma with its equality case): a meromorphic f on 𝔻 whose image has spherical area at most β < π (sphere of area π) has f#(0)^2 ≤ β/(π - β), with equality only for Möbius maps onto a cap, https://doi.org/10.1155/S1025583400000102.
- L. V. Ahlfors, Complex Analysis, 3rd ed., McGraw-Hill, 1979, Chapter 4, Section 3.4 (Theorem 13, Schwarz's lemma), for Schwarz's lemma used in the equality case.
