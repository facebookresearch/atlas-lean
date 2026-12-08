# Poincaré structures on quotients by duality-invariant kernels

Let $(\mathcal D,\Phi)$ be Poincaré and let
$p\colon\mathcal D\to\mathcal E$ be a raw Verdier projection of small stable
∞-categories. Equip $\mathcal E$ with the quadratic functor
$p_!\Phi=\operatorname{Lan}_{p^{\mathrm{op}}}\Phi$ and $p$ with the
unit refinement $\Phi\to p^*p_!\Phi$. The functor $p_!\Phi$ is a Poincaré
structure and this refinement is Poincaré if and only if $D_\Phi$ carries
$(\ker p)^{\mathrm{op}}$ onto $\ker p$. In that case the sequence

$$
 (\ker p,\Phi|_{(\ker p)^{\mathrm{op}}})\longrightarrow
 (\mathcal D,\Phi)\longrightarrow(\mathcal E,p_!\Phi)
$$

is Poincaré–Verdier, with precisely the restriction and unit form maps.

## Proof sketch

For a Poincaré refinement, duality preservation shows that its
underlying kernel is duality-invariant. Conversely, if the kernel is
invariant, restriction of the represented duality makes the restricted
form Poincaré. The cofiber of the resulting inclusion in Poincaré
∞-categories has underlying raw quotient because the forgetful functor
preserves colimits. The Poincaré–Verdier structure criterion identifies
its quadratic functor and quotient refinement with $p_!\Phi$ and the unit.

## Depends on

- [Poincare infinity-categories](../poincare-infinity-category.md)
- [Strict Verdier sequences of small stable categories](../../algebraic-k-theory/stable-categorical-k-theory/categorical-k-invariants/strict-verdier-sequence.md)
- [Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-sequence.md)

## Proof depends on

- [Exact Kan extension of quadratic and bilinear structures](../stable-completions/quadratic-left-kan-extension.md)
- [Restriction and Kan extension characterize Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-structure-criterion.md)
- [Poincaré categories are closed under limits and colimits](../poincare-category-constructions/poincare-category-limits-colimits.md)
- [The two-sided hyperbolic adjunction](../grothendieck-witt-delooping/hyperbolic-forgetful-two-sided-adjunction.md)

## Expansion

1. Construct the inherited coherent duality and the Poincaré cofiber without passing to an idempotent completion; identify its form transformation with the Kan-extension unit.

## Sources

- Calmès et al., *Hermitian K-theory for stable ∞-categories II: Cobordism categories and additivity*, Acta Mathematica 235 (2025), 149–400, [DOI 10.4310/acta.2025.n235.n2.a1](https://doi.org/10.4310/acta.2025.n235.n2.a1). Numbered results and pages refer to the [author edition v5](https://arxiv.org/abs/2009.07224v5). Example 1.1.8 with its argument (p. 18) and Proposition 1.1.4 (p. 17).
