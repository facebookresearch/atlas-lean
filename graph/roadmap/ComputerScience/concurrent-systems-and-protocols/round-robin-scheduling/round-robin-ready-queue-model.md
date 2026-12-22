# Round-robin ready-queue model

In **round-robin scheduling**, the scheduler cycles through the ready queue. It assigns each job in turn a time slice on the processor, then moves on to the next job. This rotation continues until all jobs have finished.

The fixed length of a slice is the *quantum*. It spans a positive whole number of intervals between successive timer interrupts.

## Sources

- R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, [*Operating Systems: Three Easy Pieces*](https://pages.cs.wisc.edu/~remzi/OSTEP/cpu-sched.pdf), Arpaci-Dusseau Books, version 1.10 (2023), Chapter 7, §7.7, pp. 7–8, first paragraph and Figure 7.7.
