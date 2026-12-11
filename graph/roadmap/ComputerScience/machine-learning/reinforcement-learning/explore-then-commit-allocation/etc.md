# The explore-then-commit policy

Let $k \ge 1$ and $m \ge 0$ be integers. The
explore-then-commit policy with parameter $m$ for $k$ arms is the policy (`Policy`)
$\pi = (\pi_t)_{t \ge 1}$ for which $\pi_t$ maps a history $h$ of $t - 1$ rounds to the probability
measure on the arms that puts mass $1$ on the arm chosen by explore-then-commit with parameter $m$
(`etcArm`) after $h$.

This is the source's Algorithm 1, a deterministic policy, with its ties broken toward the least
arm.

In Lean, rounds are counted from $0$: the kernel `(etc m).kernel t` maps a history `h` of $t$
rounds to the point mass at `etcArm m h`, and it is the source's $\pi_{t+1}$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, Algorithm 1, p. 92 (defines the policy for a natural number $m$ and breaks ties in the argmax arbitrarily); the least maximizing arm is taken here.
