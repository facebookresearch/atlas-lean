# Cook–Dwork–Reischuk theorem: Ω(log n) lower bound for computing OR on a CREW PRAM

Even with an arbitrary number of processors and unbounded memory, computing the OR of $n$ bits on a Concurrent-Read Exclusive-Write (CREW) PRAM requires $\Omega(\log n)$ parallel steps, strictly separating CREW PRAM from CRCW PRAM.

**Theorem (Cook, Dwork, and Reischuk, 1986).** Let $f : \{0, 1\}^n \to \{0, 1\}$ be any Boolean function with critical complexity (maximum sensitivity) $c(f) = \max_{x \in \{0,1\}^n} |\{i : f(x) \neq f(x^{\oplus i})\}|$. Every deterministic CREW PRAM (with arbitrarily many processors, arbitrarily many memory cells, and arbitrary local instruction sets) computing $f$ requires worst-case time at least

$$
\log_{b} c(f) = \Omega(\log c(f))
$$

steps, where $b = (5 + \sqrt{21})/2 \approx 4.791$.

In particular, computing the $n$-bit OR function $\mathrm{OR}_n$ (where $c(\mathrm{OR}_n) = n$) requires $\Omega(\log n)$ time on a CREW PRAM, whereas $\mathrm{OR}_n$ takes $O(1)$ time on a Common CRCW PRAM.

## Depends on

- [CREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/crew.md)
- [Constant-time OR and maximum on a common CRCW PRAM](../pram-and-work-stealing/constant-time-or-and-maximum-on-a-common-crcw.md)

## Proof depends on

- [CREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/crew.md)

## Expansion

Formalize the idealized CREW PRAM model (exclusive write: at each step $t$ and input $I$, at most one processor writes to any given memory cell $c$). Define the *affects* relation $A(p, I, t)$ (the set of input indices $i \in [n]$ whose flipping changes processor $p$'s state at step $t$ on input $I$) and $A(c, I, t)$ (the set of input indices whose flipping changes memory cell $c$'s contents at step $t$). Prove by simultaneous induction on $t$ using the exclusive-write property that $|A(p, I, t)| \le k_t$ and $|A(c, I, t)| \le \ell_t$ satisfy the coupled Fibonacci-type recurrences $k_{t+1} \le k_t + \ell_t$ and $\ell_{t+1} \le 3 k_{t+1} + \ell_t$ (since flipping any index not affecting the unique writer—or any potential writer among at most $k_{t+1}$ candidates—cannot cause a new write), yielding $k_T \le b^T$ and hence $b^T \ge c(f)$.

## Sources

- S. A. Cook, C. Dwork, and R. Reischuk, "Upper and lower time bounds for parallel random access machines without simultaneous writes", *SIAM Journal on Computing* 15(1) (1986), 87–97.
