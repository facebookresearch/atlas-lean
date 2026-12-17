# One step of the jump chain

**One step of the jump chain** of the model (Leviyang 2012, Eq. (2.12)) on the linear escape
graph, driven by the input `u = (ξ, U)`: from a state with no infected cell nothing happens;
otherwise the next event happens after `s = holdingTime P E μ x ξ`, at the target-cell density
`h' = targetFlow P.g (x.cells.length / E) x.h s`, and it is the event `pickIndex w (U ∑ w)` for
the event rates `w = eventRates P μ x.cells h'`.

## Sources

- Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12).
