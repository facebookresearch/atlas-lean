# Homomorphisms into Weil algebras are differential operators at a point

Let W be a Weil algebra over ℝ, with augmentation π: W → ℝ, and let
φ: C∞(ℝᵐ) → W be a C∞-homomorphism. Then π ∘ φ is evaluation at a unique point
p ∈ ℝᵐ, the point at which φ is **centered**. For every ℝ-linear functional
λ: W → ℝ there is a polynomial P in m variables with real coefficients such that

$$
\lambda\bigl(\varphi(f)\bigr)
 =\Bigl(P\Bigl(\frac{\partial}{\partial x_1},\ldots,
                \frac{\partial}{\partial x_m}\Bigr)f\Bigr)(p)
\qquad\text{for all } f\in C^\infty(\mathbb R^m).
$$

Thus φ(f) depends only on finitely many derivatives of f at p; in particular φ
factors through the germ algebra of C∞(ℝᵐ) at p.

## Depends on

- [Weil algebras as C∞-rings](weil-algebras-are-c-infinity-rings.md)
- [Free C∞-rings](../free-c-infinity-rings.md)
- [Real points of C∞(M)](../smooth-functions-on-manifolds/real-points-of-smooth-function-rings.md)

## Proof depends on

- [Smooth functions embed manifolds](../smooth-functions-on-manifolds/smooth-functions-embed-manifolds.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, Proposition III.5.12, with Theorem III.5.7
  for the centre; §III.9, the paragraph following Proposition III.9.2, for the
  factorization through the germ algebra.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
- E. J. Dubuc, *Sur les modèles de la géométrie différentielle synthétique*,
  Cahiers de Topologie et Géométrie Différentielle 20(3) (1979), 231–279,
  Proposition 1.10 and Corollaire 1 (local character of maps into Weil algebras).
  [Published text](https://www.numdam.org/item/CTGDC_1979__20_3_231_0.pdf).
