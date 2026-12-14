# Dolev–Halpern–Strong: Byzantine clock synchronization without authentication requires n > 3f

Without message authentication, and with faulty processes that can generate messages at any rate, clock synchronization with bounded skew and linear progress cannot be guaranteed in the presence of f ≥ 1 Byzantine processes among n ≥ 3 unless n > 3f, as long as hardware clocks have positive drift.

**Theorem (Dolev, Halpern and Strong, 1986).** Consider $n \ge 3$ processes connected by point-to-point links, so that the receiver of a message knows its immediate sender, but with no signatures: a process cannot prove to a third party what another process sent it. Each process $i$ has a hardware clock $H_i$ whose rate lies in $[(1 + \rho)^{-1}, 1 + \rho]$ for a known $\rho > 0$, messages between correct processes are delivered within a known bound, at most $f \ge 1$ processes are faulty and may behave arbitrarily, and there is no bound on the rate at which faulty processes can generate messages. A clock synchronization algorithm assigns to each correct process a logical clock $C_i$ computed from its hardware clock and the messages it receives, and must guarantee, in every execution and for all correct $i, j$ and real times $t_1 \le t_2$ after a start time: (agreement) $|C_i(t_1) - C_j(t_1)| \le \gamma$, and (linear progress) $a(t_2 - t_1) - c \le C_i(t_2) - C_i(t_1) \le b(t_2 - t_1) + c$, for constants $\gamma \ge 0$, $0 < a \le b$ and $c \ge 0$ independent of the execution. If $n \le 3f$, no clock synchronization algorithm exists. The hypotheses $n \ge 3$ and $\rho > 0$ are needed: with a single process (or a single correct process), or with drift-free clocks and no other uncertainty, using the hardware clock as logical clock satisfies both conditions.

## Expansion

The proof is an indistinguishability argument in the style of the Byzantine generals lower bounds. Partition the processes into three nonempty groups of at most $f$ each, and build a system of $k$ copies of the groups connected in a ring, in which every two adjacent copies, together with their links, behave exactly as the correct processes of an execution of the original system in which the third group is faulty. The executions are related by *timed rescaling*: multiplying real time by a factor $\lambda \in [(1 + \rho)^{-1}, 1 + \rho]$ and scaling the hardware clock rates and message delays accordingly preserves every process's view, that is, the sequence of hardware clock readings at which it receives each message, and therefore its logical clock as a function of its hardware clock. Choosing successive copies with hardware rates increasing by a factor around the ring, agreement forces the logical clocks of adjacent copies to stay within $\gamma$, while after enough time the linear progress condition forces the copies at the two ends of the chain apart by more than $(k - 1)\gamma$, a contradiction.

Srikanth and Toueg cite this result (from the conference version) as showing that, without authentication and without bounds on the message rate of faulty processes, synchronization is impossible unless $n > 3f$, and use it to show their $n > 3f$ algorithm optimal.

Key unstated prerequisites needed before this node is ready for formalization:

- Timed executions with hardware clocks of bounded positive drift and bounded message delays.
- The agreement and linear progress conditions for logical clocks.
- View-preserving timed rescaling of executions.
- The ring-of-copies construction and indistinguishability for groups of at most $f$ processes.

## Depends on

- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)

## Proof depends on

- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [No synchronous protocol for three processes reaches Byzantine agreement with one fault](../../byzantine-agreement/not-solves-three.md)
- [Timed message-passing runs](../../distributed-execution-models/timed-message-passing-runs.md)

## Sources

- Danny Dolev, Joseph Y. Halpern and H. Raymond Strong, "On the possibility and impossibility of achieving clock synchronization", *Journal of Computer and System Sciences* 32(2), 1986, 230–250, [https://doi.org/10.1016/0022-0000(86)90028-0](https://doi.org/10.1016/0022-0000%2886%2990028-0) (main impossibility result).
- T. K. Srikanth and Sam Toueg, "Optimal Clock Synchronization", Cornell University Department of Computer Science Technical Report TR 84-656, the version marked as to appear in *Journal of the ACM*, [https://hdl.handle.net/1813/6493](https://hdl.handle.net/1813/6493) (Section 1 and Section 4.2, citing the conference version of this result; read in this version).
