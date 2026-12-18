# Atomic commitment specification

For one distributed transaction, each process, whether coordinator or participant, has a vote of Yes or No. Its possible decisions are Commit and Abort. An *atomic commitment protocol* is a protocol for these processes whose executions satisfy all five conditions:

- **AC-1 (agreement).** Any two processes that decide give identical answers.
- **AC-2 (irrevocability).** Once a process decides, it keeps that decision.
- **AC-3 (validity).** A decision to commit requires a Yes vote from every process.
- **AC-4 (commit without failures).** In a failure-free execution with unanimous Yes votes, the outcome must be Commit.
- **AC-5 (termination after repair).** Take any execution in which every failure is of a kind the protocol is designed to tolerate. If at some point of that execution every failure that has occurred has been repaired, and no new failure then occurs for a sufficiently long time, every process eventually decides.

## Depends on

- [Sites and failures in atomic commitment](commitment-sites-and-failures.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, [*Concurrency Control and Recovery in Database Systems*](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter7.pdf), Addison-Wesley, 1987, §7.3, pp. 223 to 224 (coordinator, participants, votes, decisions and conditions AC1 to AC5).
- L. Alvisi, [*Atomic Commit*](https://www.cs.utexas.edu/~lorenzo/corsi/cs371d/08F/notes/week3.pdf), CS 371D, University of Texas at Austin, Fall 2008, PDF p. 1 (setup) and p. 2 (AC specification, upper left).
