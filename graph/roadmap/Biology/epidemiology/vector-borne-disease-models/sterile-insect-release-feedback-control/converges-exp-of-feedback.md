# The state feedback eliminates the wild population

Let `(E, M, F, Ms)` solve the
controlled system with release rate `u` in the nonnegative orthant. If
`(offspringNumber p - 1) / γ < α`, `0 < ω` and `feedbackBound p α ω (E t) (M t) (Ms t) ≤ u t`
for every `t ≥ 0`, that is `u ≥ α max(M', 0) + ω α M + (δs - ω) Ms`, then `(E, M, F)`
converges exponentially to the extinction state: `ConvergesExp E M F`.

## Sources

- P.-A. Bliman, *Basic offspring number and robust feedback design for the biological control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference (ECC); preprint arXiv:2410.23729v2, Section IV, Theorem 3 and Eq. (12).
