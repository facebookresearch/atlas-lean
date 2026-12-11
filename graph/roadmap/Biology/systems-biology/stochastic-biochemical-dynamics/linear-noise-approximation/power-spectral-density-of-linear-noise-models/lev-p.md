# Lev P

The numerator coefficient `P_α` of the descending recursion from `Pₙ = P'ₙ = 0`:
`P_{α-1} = q_α C + P'_{α-1} Jᵀ − J P'_{α-1} − J P_α Jᵀ`, with `P'_{α-1}` and `q_α` as in that
recursion, and `P_α = 0` for `α ≥ n`. It is symmetric when `C` is symmetric, as
`psd_leverrier_faddeev_recursion` states; this definition does not prove it. Rawat and Martiniani
(Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear time-invariant
system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the Jacobian `A` of
negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted theorem below
writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices.
