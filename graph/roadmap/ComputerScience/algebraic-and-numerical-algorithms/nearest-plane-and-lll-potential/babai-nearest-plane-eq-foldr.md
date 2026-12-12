# Accumulating the output instead of the residual

For a finite ordered family in a real
inner product space, start at the zero lattice vector and add each rounded multiple to the
current output `y`, taking the residual to be `t - y`. This gives the same result as the
nearest-plane sweep, with the same division and rounding conventions.
