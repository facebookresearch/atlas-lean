# Lamport's fast mutual exclusion algorithm

Using only atomic reads and writes, Lamport's algorithm solves mutual exclusion with deadlock freedom for $N$ processes, and a process entering and leaving the critical section without contention performs only five writes and two reads of shared memory.

**Theorem (Lamport, 1987).** Let processes with identifiers $1, \dots, N$ share registers $x$ and $y$, each able to hold any value in $\{0, 1, \dots, N\}$, that is, every process identifier and $0$ ($y$ initially $0$; the initial value of $x$ is irrelevant), and Boolean registers $b[1], \dots, b[N]$, initially false, accessed only by atomic reads and atomic writes. Process $i$ runs the following entry protocol, critical section and exit protocol:

$$
\begin{array}{l}
\textit{start}: \ b[i] := \mathrm{true};\ x := i;\\
\quad \textbf{if } y \ne 0 \textbf{ then } b[i] := \mathrm{false};\ \textbf{await } y = 0;\ \textbf{goto } \textit{start} \textbf{ fi};\\
\quad y := i;\\
\quad \textbf{if } x \ne i \textbf{ then } b[i] := \mathrm{false};\ \textbf{for } j := 1 \textbf{ to } N \textbf{ do await } \neg b[j] \textbf{ od};\\
\qquad \textbf{if } y \ne i \textbf{ then await } y = 0;\ \textbf{goto } \textit{start} \textbf{ fi fi};\\
\quad \text{critical section};\ y := 0;\ b[i] := \mathrm{false}.
\end{array}
$$

Assume the critical section and the code outside the protocol do not modify $x$, $y$ or the $b[j]$, that every critical section terminates, that no process crashes while executing the protocol or its critical section, and that scheduling is fair: every process that has not halted outside the protocol takes infinitely many steps. Then:

1. (Mutual exclusion.) No two processes are in their critical sections at the same time.
2. (Deadlock freedom.) If some process is trying to enter its critical section, then some process (perhaps a different one) eventually is in its critical section.
3. (Fast path.) A passage of process $i$ is *uncontended* if no other process executes any step of its entry protocol, critical section or exit protocol between the first and the last step of the passage, and $y = 0$ when it starts. In an uncontended passage, process $i$ performs exactly five writes ($b[i]$, $x$, $y$, and in the exit $y$, $b[i]$) and two reads ($y$, then $x$) of shared memory per passage.

The algorithm does not guarantee starvation freedom: an individual process may wait forever.

## Expansion

The paper argues informally that the contention-free access sequence write $x$, read $y$, write $y$, read $x$, followed by an exit write of $y$, is the minimal one, and shows that two more accesses (setting and clearing $b[i]$) are needed when no bound on the length of the critical section is assumed. Correctness is proved for a generic algorithm, with labelled control points and an abstract statement "achieve $P_i$", by a slightly modified Owicki–Gries argument: one attaches assertions to the control points of each process, verifies sequential correctness and noninterference, and then shows that both concrete algorithms implement "achieve $P_i$" (for the algorithm above, by the scan of the $b[j]$ flags). Deadlock freedom is proved from leads-to properties of the generic algorithm under an assumption (Assumption T) that the concrete algorithm discharges because every $b[j]$ eventually becomes and stays false.

A first variant (Algorithm 1) replaces the flags by a timed delay and needs an upper bound on the time spent in the critical section.

Key unstated prerequisites needed before this node is ready for formalization:

- An interleaving semantics for processes communicating through atomic read/write registers, with control points and program annotations
- The Owicki–Gries method (sequential correctness plus noninterference) for proving the mutual exclusion invariant
- Leads-to reasoning under fairness for deadlock freedom, and the definition of a contention-free passage

## Depends on

- [The asynchronous shared-memory model](../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [The mutual exclusion problem](the-mutual-exclusion-problem.md)

## Proof depends on

- [The asynchronous shared-memory model](../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [The mutual exclusion problem](the-mutual-exclusion-problem.md)

## Sources

- Leslie Lamport, "A fast mutual exclusion algorithm", *ACM Transactions on Computer Systems* 5(1), 1987, pp. 1–11, [https://doi.org/10.1145/7351.7352](https://doi.org/10.1145/7351.7352) (main result, stated in the abstract).
- Leslie Lamport, "A Fast Mutual Exclusion Algorithm", Digital Equipment Corporation Systems Research Center report (November 14, 1985, revised October 31, 1986), author's copy, [https://lamport.azurewebsites.net/pubs/fast-mutex.pdf](https://lamport.azurewebsites.net/pubs/fast-mutex.pdf) (Section 2, Figure 2; Section 3.1, mutual exclusion; Section 3.2, deadlock freedom).
