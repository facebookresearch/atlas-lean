# Work and storage for an alignment table

Let $x$ and $y$ be finite sequences of lengths $m$ and $n$. Index the
alignment table by the lengths of pairs of prefixes, including the empty
prefixes. The grid is $G=\{0,\ldots,m\}\times\{0,\ldots,n\}$.

Take as input a finite trace of the sweep. Each step records two things:

- the position $(i,j)\in G$ evaluated at that step, or a marker for no
  evaluation;
- the number of score slots actually reserved at that instant, including
  reserved slots not yet filled.

Record each evaluation separately. Record any initial reservation and
every change in the number of slots held at once, including during
initialization and buffer exchanges. A step can therefore record a
reservation change without evaluating a cell.

The **cell work** counts steps with an evaluation, including the initial
corner and entries on the two axes. Count a repeated evaluation again.
An **interior update** is an evaluation with both indices positive.

Count a score as one cell. The **table storage** is the maximum of the
recorded reservation counts, or zero for an empty trace. The inputs are
read-only and are not counted. A fixed number of scalar temporaries may
be accounted for separately.

Use unit cost for accessing a letter or table entry, looking up a column score, adding scores and comparing them. This measures score computation, not the bit complexity of arithmetic or the space for a traceback.

## Depends on

- [Pairs of prefixes](pairwise-sequence-alignment/prefix-pairs.md)

## Proof depends on

None; this is a definition.

## Sources

- Bonnie Berger (lecturer), Yuriy Brun (scribe), Alexander Ihler (editor), [*Global Sequence Alignment*](https://courses.csail.mit.edu/18.417/fall01/lecture-02.pdf), MIT 18.417, Lecture 2, 13 September 2001, pp. 2-5 and 2-6, for constant work per cell and storage of the current and previous rows or columns when only the score is required.
- [*Notes on Dynamic-Programming Sequence Alignment*](https://globin.bx.psu.edu/courses/fall2001/DP.pdf), Pennsylvania State University, Fall 2001 course notes, p. 1 and p. 3, Figures 2 and 3 and the paragraph after Figure 3, for the work proportional to the product of the lengths, the sweep with general column scores and the two-row storage bound.
