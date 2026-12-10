# Output feedback through an interval observer

Let `(E, M, F, Ms)` solve the clamped
system (16a) with release rate `u` in the nonnegative orthant, and let `(EU, MU, FU, MsL)` be a
trajectory of the interval observer (16b) with gain `ωM`, driven by the measured total male
count `M t + Ms t`. Let `(offspringNumber p - 1) / γ < α` and `0 < ω`, and suppose that for
every `t ≥ 0` the release rate satisfies
`u t ≥ α max(MU'(t), 0) + ω α MU t + (δs - ω) MsL t`, where
`MU'(t) = observerMaleField p ωM (M t + Ms t) (EU t) (MU t) (MsL t)`. If `M t ≤ MU t` and
`MsL t ≤ Ms t` for every `t ≥ 0` and `0 ≤ MsL 0`, then `(E, M, F)` converges exponentially to
the extinction state: `ConvergesExp E M F`.

## Sources

- P.-A. Bliman, *Basic offspring number and robust feedback design for the biological control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference (ECC); preprint arXiv:2410.23729v2, Section VI-B, Theorem 6 and Eqs. (16)–(18).
