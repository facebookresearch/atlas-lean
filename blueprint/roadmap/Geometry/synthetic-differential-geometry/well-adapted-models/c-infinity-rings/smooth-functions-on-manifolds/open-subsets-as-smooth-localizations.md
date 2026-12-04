# Open subsets correspond to smooth localizations

Let M be a finite-dimensional real smooth manifold without boundary, Hausdorff and
second countable, and let U ⊆ M be open. There is a smooth function g: M → ℝ with
U = {x ∈ M : g(x) ≠ 0}. For every such g, restriction of functions identifies

$$
C^\infty(U)\;\cong\;C^\infty(M)\{g^{-1}\}
\;\cong\;C^\infty(\mathbb R\times M)/\bigl(t\,g(x)-1\bigr),
$$

the smooth localization of C∞(M) at g. In particular, for an open subset U ⊆ ℝⁿ
the C∞-ring C∞(U) is finitely presented.

If f: N → M is smooth, the square formed by C∞(M) → C∞(U), C∞(f) and the
restrictions to f⁻¹(U) ⊆ N is a pushout of C∞-rings: C∞(−) preserves the pullback
of an open inclusion along any smooth map.

## Depends on

- [Smooth localization](../smooth-localization.md)
- [Finitely presented C∞-rings](../finitely-presented-c-infinity-ring.md)
- [C^n manifolds with corners](../../../../differential-topology/smooth-manifolds-with-boundary-and-corners/is-manifold.md)

## Proof depends on

- [Regular level sets as smooth quotients](regular-level-sets-as-smooth-quotients.md)
- [Presentation of a principal smooth localization](../principal-smooth-localization-presentation.md)
- [Existence of smooth partitions of unity](../../../../differential-topology/partition-of-unity-existence.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, §III.6, equations (6.6)–(6.7),
  Lemma III.6.5 and Proposition III.6.7; the existence of g is recalled in the
  proof of Theorem III.3.4.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
