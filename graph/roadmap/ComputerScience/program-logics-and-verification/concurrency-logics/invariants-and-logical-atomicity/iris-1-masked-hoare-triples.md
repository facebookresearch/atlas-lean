# Masked Hoare triples in Iris 1.0

For an assertion $P$ of Iris 1.0, an expression $e:\mathrm{Exp}$, a postcondition $Q:\mathrm{Val}\to\mathrm{Prop}$ and a mask $E$, write $\mathrm{wp}_E(e,Q)$ for the weakest liberal precondition of $e$ with postcondition $Q$ at mask $E$. The *masked Hoare triple* is defined by

$$
\{P\}\ e\ \{v.\,Q(v)\}_{E}\;\triangleq\;\square\bigl(P\Rightarrow\mathrm{wp}_E(e,\lambda v.\,Q(v))\bigr).
$$

The triple itself is a pure assertion. Here $P$ is the precondition and the binder $v$ names the value returned by $e$ in the postcondition. The triple allows the invariants in $E$ to be assumed initially and requires their restoration after each physical step, not just on return. The mask may be the full mask $\top$; the expression need not be physically atomic.

## Depends on

- [Assertions in Iris 1.0](iris-1-assertions.md)
- [Invariants and masks in Iris 1.0](iris-1-invariants-and-masks.md)

## Proof depends on

None.

## Expansion

Give the recursive definition of $\mathrm{wp}_E$ in the Iris 1.0 model with its erasure relation. Specify the conditions for a value, a reduction step and a fork, including the step indices and the division of resources between the two threads at a fork.

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning (Technical Appendix)*](https://plv.mpi-sws.org/iris/appendix.pdf), 2 February 2015, §6, p. 11 (Hoare triple), and §4.2, pp. 8-9 (erasure and weakest precondition).
- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §2, pp. 3-4, Figure 4 and the paragraph before §3 (triple, return binder and purity), §4, p. 7, discussion of masks (stepwise obligation), and §7.1, p. 10, Figure 13 and the paragraph on the fixed mask (general expressions).
