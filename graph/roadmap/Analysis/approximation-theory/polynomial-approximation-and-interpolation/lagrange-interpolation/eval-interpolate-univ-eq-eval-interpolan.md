# Evaluation of the Lagrange interpolation polynomial

At any real `t`, evaluating
Mathlib's interpolating polynomial with data `f (x k)` agrees with `evalInterpolant x f t`.
The identity of the two formulas does not require the nodes to be distinct.
