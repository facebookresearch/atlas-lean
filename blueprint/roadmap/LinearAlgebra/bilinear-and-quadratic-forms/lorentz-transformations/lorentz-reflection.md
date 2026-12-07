# Lorentz Reflection

The **Lorentz reflection** in a non-null vector `u`: Mathlib's `Module.reflection` for the
Lorentz form, `v ↦ v - (2 ⟪v, u⟫_L / ⟪u, u⟫_L) • u` (`lorentzReflection_apply`). It fixes the
Lorentz-orthogonal complement of `u` and sends `u` to `-u`.
