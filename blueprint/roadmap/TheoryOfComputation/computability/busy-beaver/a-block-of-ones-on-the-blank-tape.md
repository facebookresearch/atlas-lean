# A block of ones on the blank tape

**Theorem.** For every $x \ge 1$ there is a Busy Beaver machine with $x + 1$ working states that, started on the blank tape, halts with
exactly $x + 1$ ones on its tape, in consecutive cells, and with its head on the rightmost of them.

For example, states $q_0, \dots, q_{x-1}$ each write $1$ on the blank cell they read, move right and pass to the next state; state $q_x$
writes $1$ on the blank cell it reads, moves left and stays in $q_x$, and on reading that $1$ it writes $1$, moves right and halts. For
$x = 0$ no one-state machine does this, since a halting transition moves the head off the cell it writes.

## Depends on

- [Busy Beaver machine](machine.md)
- [Halting on the blank tape](halts.md)
- [Number of ones after $t$ steps](ones-at.md)

## Proof depends on

None.

## Sources

- T. Radó, "On non-computable functions", *Bell System Technical Journal* 41(3):877–884, 1962: Section V, the machine $M_x^0$ in the proof
  of the Theorem (p. 881), which "prints on an all-zero tape $x + 1$ consecutive ones and stops under the right-most one of these ones".
