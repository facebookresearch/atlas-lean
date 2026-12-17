# Robustness of the state feedback

Let `(E, M, F, Ms)` solve the controlled system with
release rate `u` in the nonnegative orthant. Let `0 < γL ≤ γ`, `offspringNumber p ≤ NU`,
`νL ≤ ν`, `νE ≤ νEU`, `δML ≤ δM` and `δs ≤ δsU`, let `(NU - 1) / γL < α`, `0 < ω`,
`δML ≤ ω` and `δsU ≤ ω`, and let `E t ≤ EU t`, `M t ≤ MU t` and `MsL t ≤ Ms t` for every
`t ≥ 0`. If for every `t ≥ 0` the release rate `u t` is at least the maximum of
`α (1 - νL) νEU EU t + α (ω - δML) MU t + (δsU - ω) MsL t`, of
`ω α MU t + (δsU - ω) MsL t` and of `0`, then `(E, M, F)` converges exponentially to the
extinction state: `ConvergesExp E M F`.

## Sources

- P.-A. Bliman, *Basic offspring number and robust feedback design for the biological control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference (ECC); preprint arXiv:2410.23729v2, Section V-A, Theorem 4.
