# Susceptible Rhs

Closed susceptible right-hand side `-b * s * (1 + d - s + (c / b) * log s)` at `s > 0`,
with transmission rate `b`, recovery parameter `c`, and initial infected size `d`.
The quotient uses Lean's convention `c / 0 = 0`.
