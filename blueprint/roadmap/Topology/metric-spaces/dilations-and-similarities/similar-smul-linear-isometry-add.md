# Similarity transformations give similar families

For real normed spaces `E` and `F`,
every nonzero scale `c : ℝ`, linear isometry `Q : E →ₗᵢ[ℝ] F`, translation `t : F` and family of
points `v : ι → E`, the family `i ↦ c • Q (v i) + t` is similar to `v`, with ratio `|c|`. This
is Mathlib's `Similar.comp_left` for the dilation `DilationEquiv.smulTorsor t hc` after `Q`.

## Sources

- I. P. Egorov, "Similarity", Encyclopedia of Mathematics, <https://encyclopediaofmath.org/index.php?title=Similarity&oldid=31636>, first paragraph (a similarity multiplies every distance by its coefficient; figures related by a similarity are similar).
