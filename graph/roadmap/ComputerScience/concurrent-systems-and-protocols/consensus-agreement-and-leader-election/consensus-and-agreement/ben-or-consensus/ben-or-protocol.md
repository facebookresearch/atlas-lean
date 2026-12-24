# Ben-Or's randomized consensus protocol

Let $n \ge 2$ processes run asynchronously under a strong adversary with a bound of $f$ crashes, where $0 \le f < n/2$. Each process starts with its input bit as its estimate. It runs rounds numbered $k = 1, 2, \ldots$ at its own pace. Each round has two phases: one report exchange and one proposal exchange. Each message identifies its round and phase.

1. **Reports.** Send the current estimate to all processes, including the sender. Collect round $k$ reports from $n-f$ distinct processes. If more than $n/2$ of these reports carry the same bit $v$, propose $v$. Otherwise propose the symbol $?$ (no bit).
2. **Proposals.** Send the proposal to all processes, including the sender. Collect round $k$ proposals from $n-f$ distinct processes. Decide a bit $v$ exactly when it occurs in at least $f+1$ of these proposals. Whether or not there is a decision, if any proposal in the collection carries a bit, take that bit as the next estimate. If all carry $?$ instead, toss the local coin and take its outcome as the next estimate.

The process continues to the next round even after a decision.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 3 (setting and inputs), §4, Figure 1, lines 0 to 12 (protocol and continuation after a decision).
- Original protocol as credited by Aguilera and Toueg, §4 and reference 8: M. Ben-Or, *Another advantage of free choice (Extended Abstract): Completely asynchronous agreement protocols*, [PODC 1983](https://doi.org/10.1145/800221.806707) (not read; unverified).
- Historical attribution only: J. Aspnes, *Notes on Theory of Distributed Systems*, Yale University, 2020, [arXiv:2001.04235v1](https://arxiv.org/abs/2001.04235v1), §23.2, p. 206.
