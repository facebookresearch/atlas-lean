# The integral `L₁`

**The integral `L₁`** of Kersting, Siri-Jégousse and Wences (Section 3):
`L₁(n, b) = ∫₀¹ Γ(b - p) / Γ(b + 1) · Γ(n - b + p) / Γ(n - b + 1) · dp / (Γ(1 - p) Γ(1 + p))`,
with `n` and `b` cast to `ℝ`. By Theorem 3.1 of the source (stated, not proved, in the wanted
theorem `siteFrequencySpectrum_bolthausenSznitman`), for `1 ≤ b ≤ n - 1` the expected total length
of the branches of the Bolthausen–Sznitman `n`-coalescent that subtend exactly `b` genes is
`n L₁(n, b)`. For these `b`, the only point of `[0, 1]` where Lean's conventions change the
integrand is `p = 1`, where Lean reads `Γ(0)` as `0`: a null set.
