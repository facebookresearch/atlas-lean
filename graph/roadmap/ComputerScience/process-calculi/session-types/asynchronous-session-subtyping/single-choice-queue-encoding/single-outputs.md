# Single-output binary session types

A binary session type has **single outputs** if every output selection in the term has exactly one labeled continuation, of the form $\oplus\{l:T\}$. Input branchings may have any arity allowed by the binary session syntax. The restriction holds within every continuation and recursion body; recursion variables and $\mathbf{end}$ are allowed. Write $T^{\mathrm{out}}$ for this class.

## Depends on

- [Binary session syntax and asynchronous subtyping](../asynchronous-subtyping-of-binary-session-types.md)

## Proof depends on

None.

## Sources

- Bravetti, Carbone and Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, Definition 3.1 ([arXiv:1611.05026v3, p. 10](https://arxiv.org/pdf/1611.05026v3#page=10)).
