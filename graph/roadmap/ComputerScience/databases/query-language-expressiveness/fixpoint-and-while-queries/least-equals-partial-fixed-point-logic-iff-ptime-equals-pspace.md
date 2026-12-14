# LFP equals PFP if and only if PTIME equals PSPACE

The following are equivalent:

1. LFP and PFP have the same expressive power on finite structures, that is, every PFP formula is equivalent to an LFP formula;
2. LFP and PFP have the same expressive power on ordered finite structures, $\mathrm{LFP}{+}{<} = \mathrm{PFP}{+}{<}$;
3. $\mathrm{PTIME} = \mathrm{PSPACE}$.

In both logics, fixed point formulas are taken without parameters.

## Depends on

- [Least, inflationary and partial fixed point logics](least-inflationary-and-partial-fixed-point-logics.md)
- [Logics capturing a complexity class](logics-capturing-a-complexity-class.md)
- [Polynomial time on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)
- [Polynomial space on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/pspace.md)

## Proof depends on

- [LFP and IFP capture PTIME on ordered structures](least-fixed-point-logic-captures-ptime-on-ordered-structures.md)
- [PFP captures PSPACE on ordered structures](partial-fixed-point-logic-captures-pspace-on-ordered-structures.md)

## Expansion

- The proof translates a PFP or LFP formula $\varphi$ with at most $k$ variables into a formula over the ordered canonical structure $C_k(\mathfrak A)$ of $k$-variable types, and back (Lemma 11.25, p. 230). If PTIME equals PSPACE, a PFP formula over $C_k(\mathfrak A)$ is computable in polynomial time, hence LFP-definable there, and its translation back is an LFP formula equivalent to $\varphi$.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, page numbers of the author's PDF <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>, Theorem 11.26 (Abiteboul–Vianu) and its proof, p. 230, and Corollary 11.27, p. 231; the bibliographic notes credit the theorem to Abiteboul and Vianu, p. 232.
