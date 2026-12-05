# Busy Beaver machines compute every computable function in unary

Write a number $y$ in unary as a block of $y + 1$ consecutive ones.

**Theorem.** For every computable $F : \mathbb{N} \to \mathbb{N}$ there are $C \ge 1$ and a Busy Beaver machine $M_F$ with $C$ working
states with the following property. Let $x \in \mathbb{N}$, and start $M_F$ in its initial state on a tape with ones in cells
$h - x, \dots, h$, a $0$ in cell $h - x - 1$ and in every cell to the right of $h$, and any symbols in the cells to the left of $h - x - 1$,
with the head on cell $h$. Then $M_F$ halts, never scanning a cell to the left of $h - x - 1$ and leaving every cell up to $h$ as it was;
when it halts, cell $h + 1$ holds $0$, cells $h + 2, \dots, h + F(x) + 2$ hold ones, every cell to their right holds $0$, and the head is on
cell $h + F(x) + 2$.

So $M_F$ appends $F(x)$ in unary, after one blank cell, to the unary block of $x$ that it starts under. Applied after a machine that
leaves its head on the rightmost one of such a block, it can be chained ([Running one Busy Beaver machine after another](running-one-machine-after-another.md)).

## Depends on

- [Busy Beaver machine](machine.md)
- [Busy Beaver machine configuration](config.md)
- [One step of a Busy Beaver machine](step.md)

## Proof depends on

None.

## Sources

- S. C. Kleene, *Introduction to Metamathematics*, North-Holland, 1952: Chapter XIII (computable functions), where every general
  recursive function is shown to be computable by a Turing machine in this sense.
- T. Radó, "On non-computable functions", *Bell System Technical Journal* 41(3):877–884, 1962: Section V, the machine $M_F$ in the proof of
  the Theorem (p. 881), which computes $F$ "in the sense described in Kleene".
