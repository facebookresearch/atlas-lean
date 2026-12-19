# Linear loops with polynomial guards on integer inputs

Termination on every integer input of a loop with a rational linear update and polynomial guards, for strict and for non-strict guards. The initial state must be integral, but the update need not preserve integrality.

Prerequisite: [Hilbert's tenth problem over the integers is undecidable](../../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z.md).

- [Termination on integer inputs for a linear loop with polynomial guards](termination-on-integer-inputs.md)
- [The halving loop of a polynomial terminates on integer inputs exactly when the polynomial has no integer root](halving-reduction.md)
- [Termination on integer inputs is undecidable for strict polynomial guards](strict-guards.md)
- [Termination on integer inputs is undecidable for non-strict polynomial guards](non-strict-guards.md)

## Related problem

For the strict guard with **real** initial states, Xia and Zhang conjecture that termination is undecidable. This is a different choice of initial states from the one on the pages above.

## Sources

- Bican Xia and Zhihai Zhang, [*Termination of Linear Programs with Nonlinear Constraints*](https://arxiv.org/pdf/0904.3588v1), arXiv:0904.3588v1 (2009), §2, Definition 1 and Theorems 1 and 2, pp. 2–3, for the integer inputs; §4, Conjecture, p. 16, for the real case. Journal version: [*Journal of Symbolic Computation* 45(11) (2010), 1234–1249](https://doi.org/10.1016/j.jsc.2010.06.006) (not read; unverified).
