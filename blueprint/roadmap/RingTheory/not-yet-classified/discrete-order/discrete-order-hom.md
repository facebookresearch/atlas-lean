# Discrete Order Hom

The integer order as an additive homomorphism `Additive Kˣ →+ ℤ`.

For `v : Valuation K ℤᵐ⁰`, sends `x : Additive Kˣ` to `-log(v (x.toMul))`.
Its evaluation on `ofMul u` is `ord_v(u) = -log(v u)`, the discrete
valuation order normalizing `v u = exp(-ord_v(u))`.
