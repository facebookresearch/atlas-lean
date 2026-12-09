# A specification for three strict-saddle predicates

Fix a real-valued function f on ℝᵈ.
Let m(x) be the infimum of the Hessian Rayleigh quotient over nonzero vectors, with
H(x) = D(∇f)(x). A point x is a strict saddle iff ∇f(x) = 0 and m(x) < 0.
For ε,ρ > 0 and a globally ρ-Lipschitz Hessian in operator norm, x is approximately
second-order stationary iff ‖∇f(x)‖ ≤ ε and m(x) ≥ −√(ρε).
For α,γ,ε,δ > 0, the robust property holds iff every x has ‖∇f(x)‖ ≥ ε or m(x) ≤ −γ,
or there is a local minimiser z with ‖x−z‖ ≤ δ such that f is α-strongly convex on the
closed ball of radius 2δ about z. All vector norms are Euclidean; strong convexity uses
Mathlib's modulus α / 2 * r². This specification imposes no positivity condition on d
and no differentiability condition on f.
