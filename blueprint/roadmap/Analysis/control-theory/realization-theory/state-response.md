# State Response

For nonnegative time `t`, the state of a linear system with state matrix `A`, input
matrix `B`, initial state `x₀` and input `u` is
$x(t) = e^{tA} x_0 + \int_0^t e^{(t-\tau)A} (B u(\tau))\,d\tau$.
The integral is the interval Bochner integral.
