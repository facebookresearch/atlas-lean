# Likelihood Score

The score of a function `ℓ` at a point `θ`: its coordinate `a` is the Fréchet derivative of `ℓ`
at `θ` applied to the unit vector $e_a$ with entry $1$ in coordinate `a` (`Pi.single`), the partial
derivative in coordinate `a` ($0$ where `ℓ` is not differentiable).
