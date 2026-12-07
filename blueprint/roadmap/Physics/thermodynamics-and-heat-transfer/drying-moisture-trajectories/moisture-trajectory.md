# Drying moisture trajectory

At fixed equilibrium moisture `Xeq`, with critical
moisture `Xc`, initial moisture `X0`, constant rate parameter `c`, and falling-rate parameter
`kd`, use `X0 - c * t` through time `(X0 - Xc) / c` when `Xc < X0`. After that time use
`Xeq + (Xc - Xeq) * exp (-kd * (t - (X0 - Xc) / c))`. When `X0 ≤ Xc`, instead use
`Xeq + (X0 - Xeq) * exp (-kd * t)` at every time. The formulas are extended to all real
inputs using real division (in particular, division by zero is zero).
