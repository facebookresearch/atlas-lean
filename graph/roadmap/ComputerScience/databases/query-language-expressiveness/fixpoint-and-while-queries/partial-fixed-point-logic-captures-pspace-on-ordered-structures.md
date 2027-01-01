# PFP captures PSPACE on ordered structures

PFP captures PSPACE on the class of ordered finite structures: $\mathrm{PFP}{+}{<} = \mathrm{PSPACE}$.

## Depends on

- [Least, inflationary and partial fixed point logics](least-inflationary-and-partial-fixed-point-logics.md)
- [Logics capturing a complexity class](logics-capturing-a-complexity-class.md)
- [Polynomial space on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/pspace.md)

## Proof depends on

None.

## Expansion

- PFP formulas are evaluated in polynomial space: for a $k$-ary partial fixed point on a structure of size $n$, the stages are computed one after another for at most $2^{n^k}$ steps, checking whether a fixed point is reached.
- Conversely, the simulation of the Immerman–Vardi theorem is modified to model the accepting condition of a polynomial-space Turing machine by a partial fixed point; the source leaves the details as Exercise 10.9 (p. 207).

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, page numbers of the author's PDF <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>, Theorem 10.15 and the explanation after it, pp. 194–195; the bibliographic notes credit it to Vardi, p. 206.
