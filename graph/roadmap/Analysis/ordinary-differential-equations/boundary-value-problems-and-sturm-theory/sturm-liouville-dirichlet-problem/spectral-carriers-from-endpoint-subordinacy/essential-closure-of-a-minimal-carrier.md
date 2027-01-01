# The support of an absolutely continuous measure from a minimal carrier

Let $m$ be Lebesgue measure on the real line and let $\nu$ be a positive
Borel measure on $\mathbb R$ absolutely continuous with respect to $m$.
Call a Borel set $N$ a minimal carrier if $\nu(\mathbb R\setminus N)=0$
and every Borel subset of $N$ of zero $\nu$-measure has zero $m$-measure.

For such an $N$ and every Borel set $B$ one has

$$
\nu(B)=0\quad\Longleftrightarrow\quad m(B\cap N)=0.
$$

In particular the closed support of $\nu$, meaning the points whose
every open interval neighbourhood has positive $\nu$-measure, is exactly
the essential closure of $N$:

$$
\operatorname{supp}\nu=
\{x\in\mathbb R:m((x-r,x+r)\cap N)>0\text{ for every }r>0\}.
$$

Any two such carriers differ by a Lebesgue-null set. The measure $\nu$
need not have finite total mass. For the zero measure every minimal
carrier is Lebesgue-null and the support is empty.

## Depends on

- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Absolute continuity of measures](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Monotonicity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Countable subadditivity](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

Check the carrier convention against the source and distinguish the
null-set comparison on Borel sets from its application to open intervals.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed.,
  AMS Graduate Studies in Mathematics 157, §3.2, (3.82)–(3.83), p. 116,
  and Appendix A, p. 338, for the terminology. The null-set comparison
  and its consequences are derived here.
