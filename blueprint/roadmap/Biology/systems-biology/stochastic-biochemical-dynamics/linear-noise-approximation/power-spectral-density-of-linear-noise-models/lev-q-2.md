# Lev Q'

The denominator auxiliary matrix `Q'_α`: the recursion of `P'_α` with `C` replaced by the
identity, from `Qₙ = Q'ₙ = 0`, so that `Q'_{α-1} = J Q_α − Q_α Jᵀ − J Q'_α Jᵀ`, and `Q'_α = 0` for
`α ≥ n`. Rawat and Martiniani (Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for
a linear time-invariant system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of
the Jacobian `A` of negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the
wanted theorem below writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices.
