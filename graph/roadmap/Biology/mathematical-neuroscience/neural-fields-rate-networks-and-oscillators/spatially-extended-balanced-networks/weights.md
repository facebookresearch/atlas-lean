# Weights

The effective weight from presynaptic population `b` to postsynaptic population `a` is
`weights p j q a b = 12 * p a b * j a b * q b`. The formula accepts arbitrary real inputs.
In the model, `p a b` is the spatial mean connection probability; the connection probability
at `(x,y)` is `12 * p a b * (min x y - x*y)` and must lie in `[0,1]` on the unit square.
The synaptic strength `j a b` is positive in the excitatory column and negative in the
inhibitory column, and the two positive population fractions `q b` sum to one.

## Sources

- Ebsch and Rosenbaum (2020), Eqs. (2), (3), (7), <https://doi.org/10.1186/s13408-020-00085-w>.
