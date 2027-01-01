# Azar–Naor–Rom: online load balancing with restricted assignment

Azar, Naor and Rom showed that for online load balancing in which each job may run only on a given nonempty subset of $n$ machines, greedy assignment is $(\lceil \log_2 n \rceil + 1)$-competitive, that no deterministic online algorithm beats $\lceil \log_2(n+1) \rceil$, and that randomization helps only by a constant factor.

**Theorem (Azar–Naor–Rom, 1995).** Fix $n \ge 1$ machines. In *online load balancing with restricted assignment*, a finite nonempty sequence of jobs arrives one at a time; job $j$ reveals a weight $w_j > 0$ and a **nonempty** set $M_j \subseteq \{1, \dots, n\}$ of allowed machines, and must be assigned irrevocably on arrival to a machine in $M_j$. The cost is the maximum machine load (sum of weights assigned to a machine), and $\mathrm{OPT}(\sigma) > 0$ is the minimum cost of an assignment of the whole sequence $\sigma$ respecting the sets $M_j$. (The empty sequence has cost $0$ for every algorithm and is excluded.)

(a) For arbitrary weights, the greedy algorithm, which assigns each job to an allowed machine of currently minimum load (ties broken arbitrarily), satisfies $\mathrm{GREEDY}(\sigma) \le (\lceil \log_2 n \rceil + 1) \cdot \mathrm{OPT}(\sigma)$ for every $\sigma$.

(b) For every deterministic online algorithm $A$ there is a sequence of unit-weight jobs ($w_j = 1$) with $A(\sigma) \ge \lceil \log_2(n+1) \rceil \cdot \mathrm{OPT}(\sigma)$.

(c) Against an oblivious adversary (the job sequence is fixed in advance, independently of the algorithm's random choices), for every randomized online algorithm there is a sequence of unit-weight jobs whose allowed sets admit an assignment of maximum load $1$ (so $\mathrm{OPT} = 1$) and on which the algorithm's expected maximum load is at least $\ln n$.

## Expansion

For (a), let $\ell = \mathrm{OPT}(\sigma)$; every weight is at most $\ell$. If greedy raises a machine above load $i\ell$ with a job $j$, then just before that assignment the machine had load above $(i-1)\ell$, and since greedy chose a least loaded machine of $M_j$, every machine of $M_j$ had load above $(i-1)\ell$; the optimal assignment places $j$ on one of them, and each machine receives at most $\ell$ in the optimal assignment. This gives a recurrence for loads. Let $W_i$ be the total load that greedy puts between the levels $(i-1)\ell$ and $i\ell$, over all machines, and $R_i$ the total load above $i\ell$. If a part $r_j > 0$ of the weight of job $j$ lies above $i\ell$, then just before that assignment every machine of $M_j$ had load at least $i\ell + r_j - w_j$. Summing over the jobs that the optimal assignment puts on one machine, of total weight at most $\ell$, gives $R_i \le W_i$, hence $R_{i-1} = W_i + R_i \ge 2R_i$. As $R_0 \le n\ell$, we get $R_i \le \ell$ for $i = \lceil \log_2 n \rceil$, so no load exceeds $(\lceil \log_2 n \rceil + 1)\ell$. It is the total load above a level, not the number of machines above it, that at least halves from one level to the next: after three jobs of weight $0.1$ allowed everywhere on three machines and one unit job forced on each of the first two, $\mathrm{OPT} = 1$, three machines have load above $0$ and two have load above $1$. For (b), the adversary presents unit jobs in rounds, restricting the jobs of each round to the machines that the algorithm has loaded most heavily in the previous round, halving the candidate set each round, while an optimal assignment spreads them with load $1$. For (c), the adversary builds the instance from the algorithm's description (not its coin flips): the allowed sets form a decreasing chain $Y_1 \supseteq Y_2 \supseteq \cdots \supseteq Y_n$ with $|Y_i| = n + 1 - i$, chosen so that the expected load on $Y_i$ before step $i$ is at least $(n - i + 1)(H_n - H_{n-i+1})$; the last machine then has expected load at least $H_n \ge \ln n$, while the chain admits a perfect matching.

Key unstated prerequisites needed before this node is ready for formalization:

- The restricted assignment model with nonempty allowed sets, and the competitive ratio with no additive term.
- The load recurrence for greedy: the total load above $i\,\mathrm{OPT}$ is at most half of the total load above $(i-1)\,\mathrm{OPT}$.
- For deterministic algorithms, adaptive generation of the job sequence is equivalent to fixing it in advance.
- Randomized online algorithms against an oblivious adversary, and the harmonic-number estimate $H_n \ge \ln n$.

## Depends on

- [Online request-serving problem and competitive ratio](online-problem-and-competitive-ratio.md)
- [Randomized online strategies against an oblivious adversary](randomized-online-strategies.md)

## Proof depends on

- [Online request-serving problem and competitive ratio](online-problem-and-competitive-ratio.md)
- [Randomized online strategies against an oblivious adversary](randomized-online-strategies.md)
- [Adaptive and oblivious adversaries coincide for deterministic strategies](adaptive-equals-oblivious-for-deterministic-strategies.md)

## Sources

- Y. Azar, J. Naor and R. Rom, “The Competitiveness of On-Line Assignments”, *Journal of Algorithms* 18(2) (1995), 221–237, [doi:10.1006/jagm.1995.1008](https://doi.org/10.1006/jagm.1995.1008) (in the authors' version: Theorem 3.1 for the greedy upper bound with arbitrary weights, Theorem 3.2 for the deterministic lower bound with unit weights, and Theorem 4.3 for the randomized lower bound against an oblivious adversary).
