# Cook–Dwork–Reischuk theorem: $\Omega(\log n)$ time lower bound for CREW PRAM

Even with an arbitrary number of processors and unbounded memory, computing the OR of $n$ bits on a Concurrent-Read Exclusive-Write (CREW) PRAM requires $\Omega(\log n)$ parallel steps, strictly separating CREW PRAM from CRCW PRAM.

**Theorem (Cook, Dwork, and Reischuk, 1986).** Let $f : \{0, 1\}^n \to \{0, 1\}$ be any Boolean function with critical complexity (maximum sensitivity) $c(f) = \max_{x \in \{0,1\}^n} |\{i : f(x) \neq f(x^{\oplus i})\}|$. Every deterministic CREW PRAM (with arbitrarily many processors, arbitrarily many memory cells, and arbitrary local instruction sets) computing $f$ requires worst-case time at least

$$
\log_{b} c(f) = \Omega(\log c(f))
$$

steps, where $b = (5 + \sqrt{21})/2 \approx 4.791$.

In particular, computing the $n$-bit OR function $\mathrm{OR}_n$ (where $c(\mathrm{OR}_n) = n$) requires $\Omega(\log n)$ time on a CREW PRAM, whereas $\mathrm{OR}_n$ takes $O(1)$ time on a Common CRCW PRAM.

## Depends on

- [CREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/crew.md)
- [Constant-time OR and maximum on a common CRCW PRAM](constant-time-or-and-maximum-on-a-common-crcw.md)

## Proof depends on

None.

## Expansion

Formalize the Cook–Dwork–Reischuk influence sets $K(p, t, x)$ (input indices affecting processor $p$'s state at step $t$ on input $x$) and $L(c, t, x)$ (input indices affecting memory cell $c$'s contents at step $t$ on input $x$), together with the exclusive-write witness property: if cell $c$ is NOT written at step $t$ on input $x$, then at most one processor can write to $c$ on single-bit flips $x^{\oplus i}$ without creating a simultaneous-write violation on some two-bit flip $x^{\oplus i, j}$ (forcing $|L(c, t, x)| \le |L(c, t-1, x)| + |K(p, t-1, x)|$ + write-conflict bound). Prove the coupled recurrence $k_t \le k_{t-1} + \ell_{t-1}$ and $\ell_t \le 3 k_{t-1} + 4 \ell_{t-1}$ (giving $k_t, \ell_t \le b^t$ with $b = (5 + \sqrt{21})/2$), and note that at the output step $T$ on a max-sensitivity input $x$, the output cell must be affected by all $c(f)$ sensitive coordinates, forcing $b^T \ge c(f)$.

## Sources

- S. A. Cook, C. Dwork, and R. Reischuk, "Upper and lower time bounds for parallel random access machines without simultaneous writes", *SIAM Journal on Computing* 15(1) (1986), 87–97.
