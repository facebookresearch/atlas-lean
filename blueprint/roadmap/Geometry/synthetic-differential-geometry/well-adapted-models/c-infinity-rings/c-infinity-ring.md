# C∞-ring

A **C∞-ring** is a set A equipped, for every integer n ≥ 0 and every smooth
function f: ℝⁿ → ℝ, with an operation Φ_f: Aⁿ → A. These operations satisfy

$$
\Phi_{\pi_j}(a_1,\ldots,a_n)=a_j,\qquad
\Phi_{f\circ(g_1,\ldots,g_n)}(\mathbf a)
 =\Phi_f\bigl(\Phi_{g_1}(\mathbf a),\ldots,\Phi_{g_n}(\mathbf a)\bigr)
$$

for the coordinate projections π_j and all smooth maps g_j: ℝᵐ → ℝ. Arity zero
is included, so the constant real functions give elements of A. Interpreting
addition, multiplication, negation, zero and one gives a commutative unital
ℝ-algebra. A homomorphism h: A → B preserves every smooth operation:
h(Φ_f(𝐚)) = Φ_f(h(𝐚)), with h applied coordinatewise on the right.

Equivalently, let T∞ have objects ℝⁿ for n ≥ 0 and all smooth maps between them
as morphisms. A C∞-ring is a finite-product-preserving functor T∞ → Set; its
underlying set is its value on ℝ, and homomorphisms are natural transformations.
For a smooth manifold M, the C∞-ring C∞(M) has operation
Φ_f(h₁,…,hₙ) = f ∘ (h₁,…,hₙ).

## Depends on

- [C^n maps between normed spaces](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/cont-diff.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, §III.4, the algebraic theory T∞ introduced in the
  proof of Theorem III.4.1, recalled at the opening of §III.5.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*,
  Springer, 1991, §I.1, the unnumbered definitions of C∞-ring and homomorphism
  on pp. 15–16. [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
- E. J. Dubuc, *Sur les modèles de la géométrie différentielle synthétique*,
  Cahiers de Topologie et Géométrie Différentielle 20(3) (1979), 231–279,
  §1 opening and Example 1.1.
  [Published text](https://www.numdam.org/item/CTGDC_1979__20_3_231_0.pdf).
