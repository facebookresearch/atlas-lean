# Trajectory

Functions on `[t₀, tf]`: for each muscle an excitation, activation, tendon force,
muscle force, tendon length, fiber length, pennation angle and the extra controls
`u_F`, `u_v`, and for each joint an actuator input; the excitations, actuator inputs,
`u_F` and `u_v` are continuous, and the activations, tendon forces and fiber lengths
differentiable, on `[t₀, tf]`. Bounds and dynamics are separate path operators.
The two extra controls are used by the implicit operators. Tendon length, muscle force
and pennation are algebraic Hill-model variables.
