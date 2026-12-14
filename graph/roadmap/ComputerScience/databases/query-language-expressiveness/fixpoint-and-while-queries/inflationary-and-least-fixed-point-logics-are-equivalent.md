# Inflationary and least fixed point logics are equivalent

On finite structures, IFP and LFP have the same expressive power: every LFP formula is an IFP formula up to replacing lfp by ifp, and every IFP formula is equivalent to an LFP formula.

## Depends on

- [Least, inflationary and partial fixed point logics](least-inflationary-and-partial-fixed-point-logics.md)

## Proof depends on

- [Least, inflationary and partial fixed points of a monotone operator coincide](fixed-points-of-a-monotone-operator-coincide.md)

## Expansion

- The source derives this from the stage comparison theorem, Theorem 10.11 (p. 189): the stage comparison relations of an LFP formula are LFP-definable. It eliminates simultaneous least fixed points by Theorem 10.8 (p. 186). Using the stage comparison relation of the inflationary induction, which is LFP-definable by Theorem 10.11, a tuple is in $\mathrm{ifp}(F_\varphi)$ if and only if $\varphi$ holds of it with $R$ interpreted as the set of tuples of strictly smaller stage. The translation of LFP into IFP uses that the least and inflationary fixed points of a monotone operator coincide.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, page numbers of the author's PDF <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>, Corollary 10.12 (Gurevich–Shelah) and its proof, p. 191.
