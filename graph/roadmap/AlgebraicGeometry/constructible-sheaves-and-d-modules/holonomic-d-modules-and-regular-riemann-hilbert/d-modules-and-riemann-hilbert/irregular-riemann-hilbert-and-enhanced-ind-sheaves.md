# Irregular Riemann–Hilbert full faithfulness and functoriality via enhanced ind-sheaves

Extending the enhanced holonomic reconstruction isomorphism, D'Agnolo and Kashiwara established that the enhanced solution functor embeds $D^b_{\mathrm{hol}}(\mathcal{D}_X)^{\mathrm{op}}$ fully faithfully into $\mathbb{R}$-constructible enhanced ind-sheaves while intertwining pullback, proper direct image, tensor product, and duality.

Let $X$ be a complex manifold of dimension $n \ge 1$, let $I\mathbb{C}_X$ denote the category of ind-sheaves of $\mathbb{C}$-vector spaces on $X$, and let $E^b_{\mathbb{R}\text{-c}}(I\mathbb{C}_X)$ denote the triangulated category of $\mathbb{R}$-constructible enhanced ind-sheaves on $X$ (ind-sheaves on $X \times \mathbb{R}$ localized modulo objects pulled back from $X$, equipped with additive convolution along $\mathbb{R}$).

**Theorem (D'Agnolo–Kashiwara).** Built from the enhanced ind-sheaf $\mathcal{O}^E_X$ of tempered holomorphic functions and its holonomic reconstruction isomorphism, the enhanced solution functor

$$
\operatorname{Sol}^E_X \colon D^b_{\mathrm{hol}}(\mathcal{D}_X)^{\mathrm{op}} \longrightarrow E^b_{\mathbb{R}\text{-c}}(I\mathbb{C}_X)
$$

is fully faithful, sends holonomic complexes into $\mathbb{R}$-constructible enhanced ind-sheaves, and is compatible with inverse image, proper direct image, tensor product, and duality.

## Expansion

1. **Ind-sheaves, the subanalytic site, and tempering.** Starting with the bounded derived category of ind-sheaves, specify the subanalytic site and explain the relation between sheaves on that site and ind-sheaves. Use the [subanalytic ind-presentation](../../subanalytic-sheaves-and-tempered-distributions/subanalytic-ind-distribution-models/subanalytic-ind-presentation.md) and [tempered distribution source](../../subanalytic-sheaves-and-tempered-distributions/subanalytic-ind-distribution-models/tempered-ind-distribution-source.md) to develop the comparison and the derived construction of $\mathcal O_X^t$ from tempered distributions.
2. **Enhancement and exponential growth.** The [bordered proper direct image](bordered-ind-sheaf-proper-image.md) supplies the boundary quotient and graph pushforward used by [additive convolution on bordered representatives](bordered-additive-convolution.md). The [local real-constructibility test](real-constructible-enhanced-ind-sheaves.md) specifies the target subcategory. Prove that additive convolution descends to the enhanced quotient and identify the enhanced exponential models with real-part inequalities in the extra coordinate.
3. **Good formal structure and the normal-crossing model.** The localized exponential module supplies the rank-one factors. Establish the Kedlaya–Mochizuki reduction by modification, the ramified Hukuhara–Levelt–Turrittin decomposition into exponential factors with regular singular coefficients along a normal-crossing divisor, and the passage from that formal decomposition to the sectorial Stokes model.
4. **Constructibility, full faithfulness, and functoriality.** Starting from the linked holonomic reconstruction isomorphism, justify the comparison on derived Hom complexes and the passage to the contravariant enhanced solution functor. Give the normal-crossing reduction proving real-constructibility for all holonomic complexes, and establish the comparison maps, with their shifts, for inverse image, for direct image of good holonomic complexes whose support is proper over the target, for tensor product, and for duality.

## Depends on


- [Bernstein's inequality and finite length of holonomic $\mathcal{D}_X$-modules](bernstein-inequality-and-holonomic-d-modules.md)
- [Kashiwara–Mebkhout regular Riemann–Hilbert correspondence](riemann-hilbert-correspondence-regular-holonomic.md)
- [Lagrangian microsupport of $\mathbb{R}$- and $\mathbb{C}$-constructible sheaves](../../kashiwara-schapira-microsupport/microsupport-of-constructible-sheaves.md)
- [Actual holonomic reconstruction is Iso](../../enhanced-riemann-hilbert-correspondence/native-enhanced-riemann-hilbert/actual-holonomic-reconstruction-is-iso.md)
- [Ind Sheaf](../../ind-sheaves-and-their-operations/compact-support-ind-sheaves/ind-sheaf.md)
- [Enhanced Quotient](../../bordered-spaces-and-enhanced-ind-sheaves/enhanced-ind-quotient-models/enhanced-quotient.md)
- [Additive convolution on bordered derived ind-sheaves](bordered-additive-convolution.md)
- [Real-constructibility of enhanced ind-sheaves](real-constructible-enhanced-ind-sheaves.md)

## Proof depends on


- [Kashiwara–Mebkhout regular Riemann–Hilbert correspondence](riemann-hilbert-correspondence-regular-holonomic.md)
- [Kashiwara's constructibility theorem and microsupport–characteristic variety identity](kashiwara-constructibility-and-microsupport-comparison.md)
- [Actual holonomic reconstruction is Iso](../../enhanced-riemann-hilbert-correspondence/native-enhanced-riemann-hilbert/actual-holonomic-reconstruction-is-iso.md)
- [Localized exponential differential module](localized-exponential-d-module.md)

## Sources

- Andrea D'Agnolo and Masaki Kashiwara, "Riemann–Hilbert correspondence for holonomic D-modules", *Publications Mathématiques de l'IHÉS* **123** (2016), 69–197, Theorems 9.5.3 and 9.6.1, [DOI: 10.1007/s10240-015-0076-y](https://doi.org/10.1007/s10240-015-0076-y).
