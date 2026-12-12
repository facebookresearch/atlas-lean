# Inflationary and least fixed point logics are equivalent

On finite structures, IFP and LFP have the same expressive power: every LFP formula is an IFP formula up to replacing lfp by ifp, and every IFP formula is equivalent to an LFP formula.

## Depends on

- [Least, inflationary and partial fixed point logics](least-inflationary-and-partial-fixed-point-logics.md)

## Expansion

- The source derives this from the stage comparison theorem, Theorem 10.11 (p. 189): the stage comparison relations of an LFP formula are LFP-definable. It also uses simultaneous fixed points, Theorem 10.10 (p. 188). An IFP formula $[\mathrm{ifp}_{R,\vec x}\,\varphi](\vec t)$ for an inductive operator is equivalent to $\varphi$ with $R$ replaced by the stages preceding that of $\vec t$.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, page numbers of the author's PDF <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>, Corollary 10.12 (Gurevich–Shelah) and its proof, p. 191.
