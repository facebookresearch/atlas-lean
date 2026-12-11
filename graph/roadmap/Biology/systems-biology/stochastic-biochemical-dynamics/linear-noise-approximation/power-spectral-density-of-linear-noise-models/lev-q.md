# Lev Q

The denominator auxiliary matrix `Q_α`: the recursion of `P_α` with `C` replaced by the identity
from `Qₙ = Q'ₙ = 0`, so `Q_{α-1} = q_α I + Q'_{α-1} Jᵀ − J Q'_{α-1} − J Q_α Jᵀ`, and `Q_α = 0` for
`α ≥ n`. Rawat and Martiniani (Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for
a linear time-invariant system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of
the Jacobian `A` of negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the
wanted theorem below writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices.
