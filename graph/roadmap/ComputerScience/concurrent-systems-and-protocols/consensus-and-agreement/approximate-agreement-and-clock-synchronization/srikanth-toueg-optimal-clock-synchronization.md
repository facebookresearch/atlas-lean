# Srikanth–Toueg clock synchronization with optimal accuracy

Logical clocks can be kept within a bounded skew while drifting from real time no faster than the hardware clocks do, which no algorithm can beat; with authentication this is achieved when fewer than half the processes are faulty, which is necessary, and without authentication synchronization is achieved when n > 3f.

**Theorem (Srikanth and Toueg, 1987).** Consider $n$ processes on a reliable, error-free, fully connected message system, at most $f$ of them faulty. Each process $i$ has a physical clock $R_i$; a process is correct if it follows its algorithm and its clock satisfies $(1 + \rho)^{-1}(t_2 - t_1) \le R_i(t_2) - R_i(t_1) \le (1 + \rho)(t_2 - t_1)$ for all real times $t_2 \ge t_1$, for a known $\rho > 0$; faulty processes may behave arbitrarily and collude. There is a known bound $t_{\mathrm{del}}$ on the time to prepare, send and process a message. Processes resynchronize in rounds, process $i$ using logical clock $C^k_i$ after its $k$-th resynchronization, and $[\mathit{end}^k, \mathit{end}^{k+1}]$ denotes the real-time interval from the last correct process's start of $C^k$ to the last correct process's start of $C^{k+1}$. A *synchronization algorithm* guarantees, for all correct $i, j$, all $k \ge 1$ and all $t \in [\mathit{end}^k, \mathit{end}^{k+1}]$, *agreement* $|C^k_i(t) - C^k_j(t)| \le D_{\max}$ for a constant $D_{\max}$, and *accuracy* $(1 + \gamma)^{-1} t + a \le C^k_i(t) \le (1 + \gamma) t + b$ for a constant $\gamma$ and constants $a, b$ depending on the execution's initial conditions; it has *optimal accuracy* if this holds with $\gamma = \rho$. Then:

1. every synchronization algorithm has $\gamma \ge \rho$;
2. suppose messages are authenticated (signed, with signatures of correct processes unforgeable) and delivered within $t_{\mathrm{del}}$, $n \ge 2f + 1$, and the correct processes start their first logical clocks $C^1$ within real time $t_{\mathrm{del}}$ of each other (the initial synchronization assumed by the algorithm; the source treats initialization and the integration of new processes separately). Then there is a threshold $P_0$, depending only on $\rho$ and $t_{\mathrm{del}}$, such that for every period $P \ge P_0$ there are an increment $\alpha$ and a bound $D_{\max}$, depending only on $\rho$, $t_{\mathrm{del}}$ and $P$ (with $D_{\max} = O(t_{\mathrm{del}} + \rho P)$), for which the source's algorithm (each process broadcasts a signed round-$k$ message when its clock reaches $kP$ and starts $C^k$ on accepting $f + 1$ signed round-$k$ messages, with the source's adjustment of starting times by at most $t_{\mathrm{del}}/(2(1 + \rho))$ and rescaling of logical time) is a synchronization algorithm with optimal accuracy, its guarantees holding from $\mathit{end}^1$ on; correct processes send $O(n^2 (f + 1))$ signed messages per resynchronization;
3. for $f \ge 1$, no synchronization algorithm with optimal accuracy exists when $n \le 2f$ (a majority of correct clocks is required), so item 2 is optimal in the number of faults tolerated;
4. without authentication, if $n > 3f$, replacing signed broadcasts by the source's echo broadcast primitive gives an algorithm that achieves agreement and accuracy under the same initial-synchronization assumption, with $O(n^2)$ messages per resynchronization.

The source states that its solution achieves optimal accuracy, with optimal resilience, for crash, omission and arbitrary failures with and without authentication, and it also treats initialization and the integration of new clocks.

## Expansion

For item 1, compare two failure-free executions with the same initial states, one in which all physical clocks run at the maximal rate $1 + \rho$ and messages take time $d$, and one in which they run at the minimal rate $(1 + \rho)^{-1}$ and messages take $d(1 + \rho)^2$; no process can distinguish them, so its logical clock is the same function of its physical clock in both, and the accuracy envelope must contain both, forcing $\gamma \ge \rho$. For item 2, one proves a chain of lemmas (bounded time between the first and last correct starts of $C^k$, clocks never set back when the increment $\alpha$ is large enough, bounded resynchronization periods, agreement within $D_{\max}$), then upper and lower envelopes for $C^k_i(t)$; delaying early and advancing late starts by $\beta = t_{\mathrm{del}}/(2(1 + \rho))$ equalizes the logical length of periods to $P - \alpha + \beta$, and dividing by $\mu = P/(P - \alpha + \beta)$ gives the envelope with $\gamma = \rho$.

Item 3 uses executions with $n \le 2f$ split into two groups whose clocks run at the extreme rates, each group unable to tell which is faulty, so their logical clocks must follow different envelopes and eventually differ by more than $D_{\max}$. Item 4 combines item 2's proofs with the properties of the echo broadcast primitive for $n > 3f$.

Key unstated prerequisites needed before this node is ready for formalization:

- Hardware clocks with drift bound $\rho$, logical clocks and the resynchronization-round formalism with $\mathit{beg}^k$, $\mathit{end}^k$ and $\mathit{ready}^k$.
- The agreement and accuracy conditions and the definition of optimal accuracy.
- Unforgeable signatures and the relay of $f + 1$ signed messages.
- Indistinguishability of executions under uniform scaling of clock rates and message delays.
- The simulated authenticated broadcast primitive for $n > 3f$ in the timed setting.

## Depends on

- [Lundelius–Lynch skew bound in the lockstep drift-free model](lundelius-lynch-skew-bound-in-the-lockstep-drift-free-model.md)
- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [Authenticated Byzantine broadcast with unforgeable signatures](../../byzantine-agreement/byzantine-agreement-bounds/authenticated-byzantine-broadcast-with-unforgeable-signatures.md)

## Proof depends on

- [Lundelius–Lynch skew bound in the lockstep drift-free model](lundelius-lynch-skew-bound-in-the-lockstep-drift-free-model.md)
- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [Authenticated Byzantine broadcast with unforgeable signatures](../../byzantine-agreement/byzantine-agreement-bounds/authenticated-byzantine-broadcast-with-unforgeable-signatures.md)
- [Srikanth–Toueg simulation of authenticated broadcast for n > 3t](../../byzantine-agreement/byzantine-agreement-bounds/srikanth-toueg-simulating-authentication.md)
- [Timed message-passing runs](../../distributed-execution-models/timed-message-passing-runs.md)

## Sources

- T. K. Srikanth and Sam Toueg, "Optimal clock synchronization", *Journal of the ACM* 34(3), 1987, 626–645, [https://doi.org/10.1145/28869.28876](https://doi.org/10.1145/28869.28876) (model, the accuracy lower bound, the authenticated and echo-based algorithms with their parameter constraints and initial-synchronization assumption, and the majority requirement).
- T. K. Srikanth and Sam Toueg, "Optimal Clock Synchronization", Cornell University Department of Computer Science Technical Report TR 84-656, the version marked as to appear in *Journal of the ACM*, [https://hdl.handle.net/1813/6493](https://hdl.handle.net/1813/6493) (Section 2 for the model and conditions; Section 3 for the authenticated algorithm, its parameter constraints and theorems; numbering of this version).
