# Newton–Hensel lifting of the advice

Coefficient-wise Newton–Hensel lifting: `A₀ = C b` and
`Aₙ₊₁ = Aₙ - C ((B(X + t, Aₙ)).coeff (n + 1) / ∂Y B(t, b)) * X ^ (n + 1)`.
Here `B(X + t, Y)` is `B.map (taylorAlgHom t).toRingHom`, obtained by Taylor-shifting
its coefficients, and `∂Y B(t, b) = (B.derivative.eval (C b)).eval t` is the fixed
derivative at the advice point, not a derivative re-evaluated at `Aₙ`. Division is total:
when this derivative is zero the quotient is zero in Lean; recovery requires it to be nonzero.
