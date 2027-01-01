# LFP and IFP capture PTIME on ordered structures

Both LFP and IFP capture PTIME on the class of ordered finite structures:

$$\mathrm{LFP}{+}{<} = \mathrm{IFP}{+}{<} = \mathrm{PTIME}.$$

The page [Immerman-Vardi: FO + least fixed point is P on ordered structures](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/immerman-vardi-theorem/immerman-vardi.md) states the case of ordered graphs.

## Depends on

- [Least, inflationary and partial fixed point logics](least-inflationary-and-partial-fixed-point-logics.md)
- [Logics capturing a complexity class](logics-capturing-a-complexity-class.md)
- [Polynomial time on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)

## Proof depends on

- [Inflationary and least fixed point logics are equivalent](inflationary-and-least-fixed-point-logics-are-equivalent.md)

## Expansion

- LFP formulas are evaluated in polynomial time by induction on the formula, since a fixed point of a polynomial-time monotone operator on $U$ is reached after at most $|U|$ iterations.
- Conversely, a polynomial-time Turing machine running in time $n^k$ is simulated by a system of formulas whose simultaneous inflationary fixed point describes its tape contents, state and head position at times and positions given by $k$-tuples ordered lexicographically; simultaneous IFP reduces to IFP (Theorem 10.10, p. 188).

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, page numbers of the author's PDF <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>, Theorem 10.14 (Immerman–Vardi) and its proof, pp. 192–194.
