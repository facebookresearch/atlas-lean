# Type-2 computable real functions

Let $n$ be a nonnegative integer, $D\subseteq\mathbb R^n$, and $f:D\to\mathbb R$. For $x\in D$, a name of $x$ is a function $\gamma:\mathbb N\to\mathbb Q^n$ with $|\gamma(k)_s-x_s|<2^{-k}$ for every $k\in\mathbb N=\{0,1,\ldots\}$ and $1\le s\le n$. The function $f$ is Type-2 computable if one deterministic oracle Turing machine, for every $x\in D$, every name $\gamma$ of $x$, and every input $i\in\mathbb N$, halts with a rational output $q$ satisfying $|q-f(x)|<2^{-i}$. Here the machine has finite-state control and tapes for reading, writing, and storing finite strings; its function oracle supplies the encoded rational vector $\gamma(k)$ when queried with $k$. The program receives $i$ and accesses $x$ only through these queries.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sicun Gao, Jeremy Avigad, and Edmund M. Clarke, "δ-Complete Decision Procedures for Satisfiability over the Reals", LNAI 7364 (2012), §2.1, Definitions 2.1–2.2, PDF p. 3. http://www.cs.cmu.edu/~sicung/papers/cade2012.pdf
