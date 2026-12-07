# The second-order divided difference of a holomorphic function is holomorphic

Let `ψ` be
holomorphic on an open set `Ω` of `ℂ` containing `c`, and put

$$k(s) = \frac{\psi(s) - \psi(c) - \psi'(c)(s - c)}{(s - c)^2} \quad (s \ne c), \qquad
  k(c) = \frac{\psi''(c)}{2}.$$

Then `k` is holomorphic on `Ω`.

Here `k` is `dslope (dslope ψ c) c`; the conjuncts are its holomorphy on `Ω`, its value at `s ≠ c`,
and its value `deriv (deriv ψ) c / 2` at `c`.

## Sources

- Mathlib, `Complex.differentiableOn_dslope` in `Mathlib/Analysis/Complex/RemovableSingularity.lean`, applied twice; used for the residue evaluation in J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.2.
