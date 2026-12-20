# Input-guarded recursion in a binary session type

A binary session type belongs to $T^{\mathrm{noinf}}$ if, for every recursive subterm $\mu t.R$, each occurrence of the variable bound by this binder lies inside an input branching of $R$. In other words, the path through $R$ to that occurrence passes through a subterm $\&\{l_i:S_i\}_{i\in I}$. An output selection is not an input guard. A binder with no occurrence of its variable satisfies the condition vacuously.

## Depends on

- [Binary session syntax and asynchronous subtyping](../asynchronous-subtyping-of-binary-session-types.md)

## Proof depends on

None.

## Sources

- Bravetti, Carbone and Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, Definition 3.3 ([arXiv:1611.05026v3, p. 10](https://arxiv.org/pdf/1611.05026v3#page=10)).
