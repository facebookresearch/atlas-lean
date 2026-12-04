# Creation of a binary relation by a map

Let $\mathcal E$ have finite limits, let $S_A\rightarrowtail A\times A$ and
$S_B\rightarrowtail B\times B$ be binary relations, and let $f:A\to B$.
The map $f$ **creates $S_B$ from $S_A$** if $f\times f$ restricts to an arrow
$\bar f:S_A\to S_B$ and the square

$$
\begin{array}{ccc}
S_A&\xrightarrow{\bar f}&S_B\\
p_1\downarrow&&\downarrow p_1\\
A&\xrightarrow{f}&B
\end{array}
$$

is a pullback. Both vertical arrows are the first projections.

Equivalently, both of the following hold at every parameter object $T$:

1. **Relation preservation:** for $x,y:T\to A$, if $(x,y)$ factors through
   $S_A$, then $(fx,fy)$ factors through $S_B$.
2. **Unique lifting:** for $x:T\to A$ and $z:T\to B$ with $(fx,z)$ factoring
   through $S_B$, there is a unique $y:T\to A$ with $(x,y)$ factoring
   through $S_A$ and $fy=z$.

Both clauses are required. This is an all-parameter criterion, not a
global-point lifting test.

## Depends on

- [Finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.17, the definition of creation of a
  binary relation, its pullback square and its elementwise formulation,
  immediately before Lemma 17.2.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
