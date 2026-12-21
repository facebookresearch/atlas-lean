# Parallel time on a common CRCW PRAM

A parallel random-access machine (PRAM) has a positive number $p$ of processors with local registers and a shared memory. Parallel time counts synchronous steps. In one step each processor can read one shared cell into a register, write a register to one shared cell or perform a local operation. An instruction involving multiple shared accesses stands for a sequence of such steps.

Under the common concurrent-read, concurrent-write (CRCW) rule, several processors may read the same cell at once. A simultaneous write to a cell is legal only if all its writers supply the same value. The cell then takes that value; a cell with no writer retains its contents.

In a work-depth description the number of parallel operations can vary from round to round. Time counts rounds and work counts the operations across all rounds. Within a round, reads of a cell precede writes to that cell.

## Depends on

- [PRAM program step](../pram-steps-memory-access-legality-and-pointer-ju/pram-prog.md)
- [CRCW-Common legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/common-legal.md)
- [Priority CRCW step function](../pram-steps-memory-access-legality-and-pointer-ju/step-crcw.md)

## Proof depends on

None.

## Sources

- U. Vishkin, [*Thinking in Parallel: Some Basic Data-Parallel Algorithms and Techniques*](https://users.umiacs.umd.edu/~vishkin/PUBLICATIONS/classnotes.pdf), University of Maryland, 12 October 2010, §2.1, pp. 8–9, for the unit operations and common write rule; §2.2, pp. 12–13, for work-depth accounting and read order; §8.1, pp. 53–54, for retaining unmarked cells.
- D. R. Karger, [*6.854 Advanced Algorithms: Parallel Algorithms*](https://courses.csail.mit.edu/6.854/20/Notes/n32-parallel.html), MIT, Fall 2020 notes, first PRAM paragraph, for the synchronous time convention.
