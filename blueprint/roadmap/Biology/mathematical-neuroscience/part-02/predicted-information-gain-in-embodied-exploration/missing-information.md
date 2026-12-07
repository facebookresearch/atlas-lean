# Missing Information

For finite sets of actions `A` and states `S`, a true kernel `Θ` and a model kernel `Φ`
whose rows `Θ_{as·}` and `Φ_{as·}` are probability vectors on `S`, the missing information in
bits is `I_M(Θ‖Φ) = ∑_a ∑_s D(Θ_{as·}‖Φ_{as·})`, where
`D(p‖q) = ∑_{s'} p(s') log₂(p(s') / q(s')) ∈ [0, ∞]`. A term with `p(s') = 0` counts `0`, and an
outcome with `p(s') > 0 = q(s')` makes the divergence `∞`.

Little and Sommer (2013, Eqs. 2–3, after Pfaffelhuber 1972) define `I_M` by this sum for kernels
with rows in the probability simplex and state no convention for zero model entries.
