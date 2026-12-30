# Round-robin coordinators reach every process and avoid faulty ones

Let $L$ be a list of
$n \ge 1$ processes without repetitions, with positions $0, 1, \ldots, n - 1$, and let the
coordinator of round $r \in \mathbb{N}$ be the process $L[r \bmod n]$ at position $r \bmod n$.
Then, for every $s \in \mathbb{N}$, every process of $L$ is the coordinator of some round $r$
with $s \le r < s + n$. Moreover, let $t < n$ be a natural number and let $F$ be a finite set of
at most $t$ processes, the faulty ones. Then, for every $s \in \mathbb{N}$, some round $r$ with
$s \le r < s + t + 1$ has a coordinator that is not in $F$.

## Sources

- Both window bounds are derived here for the zero-based list schedule.
- For a cyclic assignment of phases rather than individual rounds, see [C. Dwork, N. Lynch and L. Stockmeyer, *Consensus in the Presence of Partial Synchrony*, Journal of the ACM 35(2), 1988 (§3.2.1, Algorithm 1, p. 296)](<https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf>).
- For rotating coordinators, see [T. D. Chandra and S. Toueg, *Unreliable Failure Detectors for Reliable Distributed Systems*, Journal of the ACM 43(2), 1996 (§6.2, Figure 6)](<https://doi.org/10.1145/226643.226647>) (not read; unverified).
