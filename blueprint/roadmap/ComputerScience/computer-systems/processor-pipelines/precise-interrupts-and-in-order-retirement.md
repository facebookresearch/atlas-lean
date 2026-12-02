# Precise interrupts and in-order retirement

An interrupt is precise when the saved state looks as if instructions had executed one at a time up to the interrupted instruction; a reorder buffer lets instructions finish out of order but retire, that is update the architectural state, strictly in program order, which keeps interrupts precise.

**Precise interrupt.** Let the program be executed under the sequential architectural model, in which each instruction completes before the next begins. An interrupt is *precise* if the saved process state satisfies:

1. every instruction preceding the one indicated by the saved program counter has executed and modified the process state correctly;
2. every instruction following it is unexecuted and has not modified the process state;
3. if the interrupt is caused by an exception raised by an instruction of the program, the saved program counter points to that interrupted instruction, which has either completed or not started (which of the two depends on the architecture and the cause).

Otherwise the interrupt is *imprecise*. Equivalently, the precise state is the architecturally visible register and memory state that strict sequential execution would have produced when stopped at the interrupted instruction.

**Reorder buffer.** A *reorder buffer* is a circular (first-in, first-out) buffer with head and tail pointers. When an instruction issues it receives the entry at the tail, whose index serves as its tag; the tail advances. When an instruction finishes, its result and any exception conditions are written into its entry, possibly out of program order. The entry at the head is examined: once its instruction has finished, if it raised no exception its result is written to the architectural registers (and, for a store, released to memory) and the head advances; this is *committing* or *retiring* the instruction. If the head entry carries an exception, issue stops and all further writes to the architectural state are inhibited, and the program counter kept in the entry becomes part of the saved state. Results waiting in the buffer may still be forwarded to dependent instructions.

**Retirement order.** Because the architectural state is updated only at the head, the committed instructions always form a prefix of the program order, in program order. This is how out-of-order completion, and in superscalar processors speculative execution past predicted branches, keep the outward appearance of sequential execution.

*Boundaries.* Precision is defined relative to the architecture: some instruction sets deliberately allow certain exceptions to be imprecise. Other ways to obtain precise state are in-order completion, a history buffer that saves old values for rollback, and a future file; the reorder buffer is the one that also implements register renaming in most superscalar designs. The performance costs the sources report for these schemes (for example on CRAY-1S traces) are simulation results, that is empirical estimates, not theorems.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. E. Smith and A. R. Pleszkun, "Implementing precise interrupts in pipelined processors", *IEEE Transactions on Computers* 37(5) (1988), 562–573, doi:[10.1109/12.4607](https://doi.org/10.1109/12.4607); open copy on a University of Virginia course page: <https://www.cs.virginia.edu/~evans/greatworks/smith.pdf>. Section I (the three conditions for a precise interrupt, p. 562) and Section IV ("The Reorder Buffer"), subsections A–C: circular buffer with head and tail pointers, tail index as tag, in-order writing of results from the head, and, when the head entry carries an exception, stopping issue and inhibiting further writes to the register file; simulation results in later sections are empirical.
- J. E. Smith and G. S. Sohi, "The microarchitecture of superscalar processors", *Proceedings of the IEEE* 83(12) (1995), 1609–1624, doi:[10.1109/5.476078](https://doi.org/10.1109/5.476078); open author copy (accepted manuscript dated 20 August 1995, section numbering as in the journal): <https://jes.ece.wisc.edu/papers/superscalar.pdf>. Section 1.2 (precise state under the sequential execution model: the state present had processing stopped precisely at the interrupted instruction, so that restart resumes with that instruction; footnote on architectures allowing imprecise states), Section 2 (committing or retiring), Section 3.2 and Fig. 6 (reorder buffer entries reserved and released in FIFO order) and Section 3.5 ("Committing State"): history buffer versus reorder buffer, architectural state updated in sequential program order, and reorder-buffer entries holding the program counter and interrupt conditions used by the commit logic.
