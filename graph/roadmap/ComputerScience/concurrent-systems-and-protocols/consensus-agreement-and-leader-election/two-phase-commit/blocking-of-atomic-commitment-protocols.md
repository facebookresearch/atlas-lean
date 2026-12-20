# Blocking of atomic commitment protocols

Consider protocols satisfying the [atomic commitment specification](atomic-commitment-specification.md) (AC-1 to AC-5).

**Proposition 1.** If communication failures or total failures are possible, then every atomic commitment protocol may cause processes to become blocked.

**Proposition 2.** No atomic commitment protocol can guarantee independent recovery of failed processes.

## Depends on

- [Sites and failures in atomic commitment](commitment-sites-and-failures.md)
- [Atomic commitment specification](atomic-commitment-specification.md)
- [A blocked process in atomic commitment](blocked-process.md)
- [Independent recovery in atomic commitment](independent-recovery.md)

## Expansion

- Specify the permitted executions of a general protocol, including when a failure can interrupt a local step or message delivery and what information survives a restart.
- State Proposition 1 on its own page with the allowed patterns of communication failure and total failure made precise.
- State Proposition 2 on its own page with the quantifiers over executions, failed processes and recovery steps made precise.

## Background

- [Atomic commitment and blocking of two-phase commit](atomic-commitment-and-blocking-of-two-phase.md)

## Sources

- L. Alvisi, [*Atomic Commit*](https://www.cs.utexas.edu/~lorenzo/corsi/cs371d/08F/notes/week3.pdf), CS 371D, University of Texas at Austin, Fall 2008, PDF p. 3, Propositions 1 and 2, and p. 7, upper left.
