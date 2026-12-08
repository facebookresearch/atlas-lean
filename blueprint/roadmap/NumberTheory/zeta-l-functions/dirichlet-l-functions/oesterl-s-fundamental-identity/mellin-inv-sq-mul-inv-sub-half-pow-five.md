# Oesterlé's residue bound (3.4.7)

Let `σ > 1/2` and `x > 0`, and put `L = log x`. Then

$$\int_{\sigma-i\infty}^{\sigma+i\infty} x^s\,s^2 (s - \tfrac12)^{-5}\,\frac{ds}{2\pi i}$$

is real, equal to `x^{1/2} (L²/2 + L³/6 + L⁴/96)` for `x ≥ 1` and to `0` for `x ≤ 1`, and it is at
most `x^{1/2} L² (L + 8)²/96`.

Here the integral is Mathlib's `mellinInv σ (fun s => s ^ 2 * ((s - 1/2) ^ 5)⁻¹) x⁻¹` (Mathlib's
inverse Mellin transform is taken against `x^{-s}`), and `≤` is the order of `ComplexOrder`.

## Sources

- recomputed; Oesterlé states (3.4.7) "en utilisant le théorème des résidus", J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.7) (p. 317).
