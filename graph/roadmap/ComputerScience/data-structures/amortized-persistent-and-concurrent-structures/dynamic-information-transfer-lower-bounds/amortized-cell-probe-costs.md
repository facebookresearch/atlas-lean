# Amortized update and query cost of a dynamic cell-probe structure

For each problem
size $n$, fix sets of logical states $S_n$, updates $U_n$, queries $Q_n$ and answers $A_n$, an
initial state $\sigma_n \in S_n$ (`initial n`), an update map $S_n \times U_n \to S_n$
(`update n`) and an answer map $S_n \times Q_n \to A_n$ (`answer n`); updates change the logical
state and queries leave it unchanged. For each $n$, the structure gives a distribution of initial
memories of $s(n)$ cells (`cells n`) of $w(n)$ bits each (`width n`), and for each update or
query input a distribution of finite deterministic cell-probe programs. The number of cells is
unrestricted: $s(n)$ need not be at most $2^{w(n)}$, so an address need not fit in a word. Each
operation independently samples its program from its input's distribution, without seeing the
memory, and runs it on the current memory; only cell contents persist between operations,
including writes made by queries. Initialization is uncharged.

The structure has amortized update cost $t_u(n)$ and amortized query cost $t_q(n)$, finite
nonnegative reals, if for every $n$ and every finite interleaved sequence of $m_u$ updates and
$m_q$ queries, run from the initial memory distribution, the expected total number of probes is
at most $m_u t_u(n) + m_q t_q(n)$. The expectation is the sum over the run's outcomes of
probability times probe count, in $[0, \infty]$. Every read and every write is one probe,
repeated accesses included (`Program.run`); all other computation is free. A deterministic
structure is the case where every distribution is a point mass, and then the expected total is
the actual total.

Correctness: if `lasVegas = true` (Las Vegas), then for every $n$, every sequence and every
query $q$, every outcome of positive probability of the sequence followed by $q$ answers $q$ with
the answer map's value at $(\sigma, q)$, where $\sigma$ is the logical state that the sequence's
updates reach from $\sigma_n$. If `lasVegas = false` (Monte Carlo), there are a real $c > 0$ and a
natural number $n_0 \ge 2$ such that for every $n \ge n_0$, every sequence and every query, that
answer is returned with probability at least $1 - n^{-c}$: an error probability of
$n^{-\Omega(1)}$, with $c$ and $n_0$ the same for all sizes, sequences and queries.

The independent sampling for each operation, the finite programs and the fixed sequences are
modeling conventions of this definition.

## Sources

- M. Pătraşcu and E. D. Demaine, "Logarithmic Lower Bounds in the Cell-Probe Model", SIAM Journal on Computing 35(4) (2006) (not read; unverified), and its arXiv version [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*](<https://arxiv.org/abs/cs/0502041v2>) (not read; unverified); A. C. Yao, "Should Tables Be Sorted?", Journal of the ACM 28(3) (1981) (not read; unverified).
