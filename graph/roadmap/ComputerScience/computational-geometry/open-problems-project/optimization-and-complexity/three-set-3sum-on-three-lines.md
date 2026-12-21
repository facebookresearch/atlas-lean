# Three-set 3SUM on three horizontal lines

For finite integer sets $A,B,C$, form the planar point set

$$
P=\{(a,0):a\in A\}\cup\{(c/2,1):c\in C\}\cup\{(b,2):b\in B\}.
$$

The three-set 3SUM instance has a solution if and only if a **nonhorizontal** line passes through three distinct points of $P$. This is the GeomBase test in Demaine’s reduction. The middle row uses the exact quotient $c/2$, not integer division.

## Depends on

- [Three-set integer 3SUM](three-set-integer-3sum.md)

## Proof depends on

None.

## Sources

- Erik D. Demaine, [*6.890 Algorithmic Lower Bounds, Lecture 21*](https://courses.csail.mit.edu/6.890/fall14/lectures/L21.pdf), MIT, 18 November 2014, pp. 2–3 (3SUM′ and GeomBase).
