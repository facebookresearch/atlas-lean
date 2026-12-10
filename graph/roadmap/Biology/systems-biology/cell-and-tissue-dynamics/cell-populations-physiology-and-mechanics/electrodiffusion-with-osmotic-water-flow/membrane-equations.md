# Membrane Equations

For `t` in `(a, b)`: in each fluid region, advection–diffusion
`∂ₜcₖ + ∇·(cₖ u) = ∇·((cₖ Dₖ / (k_B T)) ∇μₖ)`, Stokes flow `η Δu - ∇p = 0` and incompressibility
`∇·u = 0`; on the membrane, on both faces, solute conservation `Jₖ·n = cₖ (w·n) + jₖ + aₖ` and
osmotic slip `u - w = j_w n`, with `w` the membrane velocity and `n` the normal pointing out of the
intracellular region, force balance `[Σ n] = F` and the elastic variation
`d/dt E(configuration) = -∫ F·w dS`; on the outer wall, no extracellular solute flux `Jₖ·ν = 0` and
no slip `u = 0`. For `t` in `[a, b]`, the passivity inequalities `[μₖ] jₖ ≥ 0` and `[ψ] j_w ≥ 0`
hold on the membrane.
