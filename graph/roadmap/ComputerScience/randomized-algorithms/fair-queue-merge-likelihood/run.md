# The fair readout uses a tape bit at each clock but ignores it when a queue is empty

Only tapes whose length equals the initial total queue population are sampled.
Ignored terminal bits remain independent fair bits on the full sample space.

## Sources

- S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 draft, §7.1, fair probabilistic branches, p. 116, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies fair binary transitions. Defined here.
