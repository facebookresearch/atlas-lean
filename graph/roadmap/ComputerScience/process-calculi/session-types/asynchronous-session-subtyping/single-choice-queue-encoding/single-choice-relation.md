# The asynchronous single-choice relation

For binary session types $T$ and $S$ over a common set of labels, write $T\ll S$ if all of the following hold:

- $T\le S$ for asynchronous subtyping;
- $T\in T^{\mathrm{out}}$: every output selection of the subtype has exactly one label;
- $S\in T^{\mathrm{in}}$: every input branching of the supertype has exactly one label;
- $T,S\in T^{\mathrm{noinf}}$: recursion in both types is input-guarded.

## Depends on

- [Asynchronous subtyping of binary session types](../asynchronous-subtyping-of-binary-session-types.md)
- [Single-output binary session types](single-outputs.md)
- [Single-input binary session types](single-inputs.md)
- [Input-guarded recursion](input-guarded-recursion.md)

## Proof depends on

None.

## Sources

- Bravetti, Carbone and Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, Definition 3.4 ([arXiv:1611.05026v3, p. 10](https://arxiv.org/pdf/1611.05026v3#page=10)).
