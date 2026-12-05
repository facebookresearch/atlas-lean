# Exact Kan extension of quadratic and bilinear structures

For an exact f:C→D between small stable categories, left Kan extension along $f^{\mathrm{op}}$ preserves exact and reduced quadratic functors. For exact f:C→D and g:A→B, extension along $f^{\mathrm{op}}$×$g^{\mathrm{op}}$ preserves bilinear functors. For quadratic Q the canonical maps (f×f)_!$B_{Q}$→$B_{f_!Q}$, f_!$\Lambda _{Q}$→$\Lambda _{f_!Q}$, and f_!($\Omega ^{\infty Q}$)→$\Omega ^{\infty }$(f_!Q) are equivalences; the last Kan extension is space-valued.

## Proof sketch

Extend f to pro-completions. Its pro-extension admits a left adjoint, so left Kan extension on opposite pro-categories is restriction along that adjoint. Factor f_! through the pro-extension of Q and restrict back to D. Exactness and quadraticity are preserved by exact restriction. Extend one variable at a time for bilinear functors. Their comparison maps reduce to filtered pro-presentations, where cross effects, linear quotients and $\Omega ^{\infty }$ commute with the relevant filtered colimits.

## Depends on

- [Extending quadratic functors to pro-objects](quadratic-pro-extension.md)
- [Symmetric bilinear spectrum-valued functors](../quadratic-structures/symmetric-bilinear-functor.md)
- [Reduced quadratic functors on a stable category](../quadratic-structures/reduced-quadratic-functor.md)
- [The linear part of a quadratic functor](../quadratic-structures/quadratic-linear-part.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [The spectral Yoneda embedding](../../stable-infinity-categories/stable-spectral-yoneda.md)
- [The adjunction of an exact pro-extension](exact-functor-pro-extension-adjunction.md)
- [Left Kan extension through the pro-adjunction](left-kan-extension-through-pro-adjunction.md)
- [Filtered continuity of the infinite-loop-space functor](omega-infinity-filtered-colimits.md)

## Expansion

1. Factor the Kan extension through the adjunction of pro-categories.
2. Show the filtered extension respects the finite tests for exactness and quadraticity.
3. Compute the comparisons with bilinear part, linear part and the space-valued infinite-loop functor.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Lemma 1.4.1 and Proposition 1.4.3 with proofs, pp. 26–28.
