# Comparing Oesterlé's products over `P_U(d)` and `P(d)`

Let `P` be a finite set of primes
(or of natural numbers),
let `U ≥ 4`, and let `G_p = eulerFactor α β α' β' p` be Euler factors

$$G_p(s) = \frac{(1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})}
  {(1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})}$$

with `‖α_p‖, ‖β_p‖, ‖α'_p‖, ‖β'_p‖ ≤ √p` for `p ∈ P`. Then, with `u = U^{-1/2}`,

$$\prod_{p \in P} \frac{|G_p(1)|}{1 + p^{-1}} \le \Bigl(\prod_{p \in P,\ p < U} |G_p(1)|\Bigr)
  \Bigl(\prod_{p \in P}\Bigl(1 + \frac1p\Bigr)\Bigr)^{-1} \Bigl(\frac{1 + u}{1 - u}\Bigr)^{2|P|}.$$

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 and Théorème 2 (p. 318).
