# Masked Hoare triples in Iris 1.0

For an assertion $P$ of Iris 1.0, an expression $e:\mathrm{Exp}$, a postcondition $Q:\mathrm{Val}\to\mathrm{Prop}$ and a mask $E$, the *masked Hoare triple* is the assertion

$$
\{P\}\ e\ \{v.\,Q(v)\}_{E}.
$$

The triple itself is a pure assertion. Here $P$ is the precondition and the binder $v$ names the value returned by $e$ in the postcondition. The triple allows the invariants in $E$ to be assumed initially and requires their restoration after each physical step, not just on return. The mask may be the full mask $\top$; the expression need not be physically atomic.

## Depends on

- [Assertions in Iris 1.0](iris-1-assertions.md)
- [Invariants and masks in Iris 1.0](iris-1-invariants-and-masks.md)

## Proof depends on

None.

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §2, pp. 3-4, Figure 4 and the paragraph before §3 (triple, return binder and purity), §4, p. 7, discussion of masks (stepwise obligation), and §7.1, p. 10, Figure 13 and the paragraph on the fixed mask (general expressions).
