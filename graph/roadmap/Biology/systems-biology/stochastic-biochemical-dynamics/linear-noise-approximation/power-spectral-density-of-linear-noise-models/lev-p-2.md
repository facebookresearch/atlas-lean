# Lev P'

The numerator coefficient `P'_α` of the descending recursion from `Pₙ = P'ₙ = 0`:
`P'_{α-1} = J P_α − P_α Jᵀ − J P'_α Jᵀ`, and `P'_α = 0` for `α ≥ n`. It is antisymmetric when `C` is
symmetric, as `psd_leverrier_faddeev_recursion` states; this definition does not prove it. Rawat and
Martiniani (Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear
time-invariant system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the
Jacobian `A` of negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted
theorem below writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices.
