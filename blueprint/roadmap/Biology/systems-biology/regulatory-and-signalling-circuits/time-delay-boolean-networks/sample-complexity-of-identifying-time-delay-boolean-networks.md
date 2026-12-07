# Sample complexity of identifying time-delay Boolean networks

**Setting.** A time-delay Boolean network on $n$ genes $V$ assigns to each target gene $z$ a Boolean function $g$ of at most $K$ input genes together with one relation: similarity $g\sim z$, prerequisite $g\prec z$, or prerequisite $g \prec \bar z$. Data are input/output pairs: an input expression pattern on $V$ and the resulting output pattern, where under a prerequisite with $g = 1$ the output of $z$ is $0$ or $1$ with probability $1/2$ each, independently of the inputs and of the other samples. A network $\mathcal N$ is *consistent* with the data if, for every set $U$ of at most $2K$ genes containing $\mathcal N$'s input genes of $z$ and every assignment of $U$ that occurs among the input patterns, the set of outputs of $z$ observed over the samples with that assignment of $U$ equals the set $\mathcal N$ allows there (both values where the relation allows both).

Write $k = \min(2K, n)$ and, for a target $z$, let $S^\ast$ be its regulator set in the true network $\mathcal N^\ast$ (the input genes of its function).

**Proposition 1 (uniqueness condition).** Suppose that for every target $z$ and every set $U$ of $k$ genes containing $S^\ast$, all $2^{k}$ assignments of Boolean values to $U$ appear among the input patterns, each together with every output value of $z$ that $\mathcal N^\ast$ allows under it. Then $\mathcal N^\ast$ is consistent with the data, and every network consistent with the data allows the same outputs of each target as $\mathcal N^\ast$ on every input pattern: the data determine the map from input patterns to allowed target outputs. They do not determine the relation and the Boolean function: a constant-one function in similarity with $z$ and a constant-zero function prerequisite to $\bar z$ both force $z = 1$ on every input.

**Proposition 2 (one sub-assignment is missed rarely).** Fix a target $z$, a set $U$ of $k$ genes containing $S^\ast$ and an assignment of $U$. For uniformly random input patterns, the probability that this assignment, together with every output of $z$ that $\mathcal N^\ast$ allows under it, fails to appear among $m$ patterns is at most

$$2\Big(1 - \frac{1}{2^{2K+1}}\Big)^{m}.$$

**Theorem 1 (sufficient sample size).** For a time-delay Boolean network on $n$ nodes with maximum indegree $K$,

$$m = O\big(2^{2K+1}(2K + \alpha)\log n\big)$$

uniformly random input patterns suffice, with probability at least $1 - n^{-\alpha}$, to identify the map from input patterns to allowed outputs of every target (exact identification in the sense of Proposition 1).

The source's Proposition 1 reads "For all subsets of [$2K$] genes, if all assignments ... of Boolean values appear in input expression patterns and all of its possible output expression patterns of the target gene are present, the identification of genetic network is determined to be unique, if it exists", and its Proposition 2 bounds the miss probability of any sub-assignment of $2K$ genes. The page changes three things. First, it uses $k = \min(2K, n)$: for $2K > n$ there is no subset of $2K$ genes and the source's hypothesis is vacuous (for $n = 3$, $K = 2$ and only the all-zero input with output $0$, the constant-zero similarity and the similarity $z = x_1$ both fit and differ elsewhere). Second, it claims only identification of the map, as the constant-one example shows is all the data can give. Third, it restricts both propositions to sets containing the true regulators: Proposition 2 fails for other sets, since with $K = 2$, $z = x_1 \wedge x_2$ by similarity and $U$ four other genes with a fixed assignment, each pattern shows that assignment with output $1$ with probability $1/64$, so at $m = 64$ the miss probability is $(63/64)^{64} \approx 0.365 > 2(31/32)^{64} \approx 0.262$. Proposition 1's proof below uses only sets containing $S^\ast$, so Theorem 1's union bound needs Proposition 2 only for them.

**Theorem 2 (worst-case lower bound).** If the maximum indegree is at most $K$, at least

$$\Omega\big(2^{K} + K\log n\big)$$

input/output pairs are required for identification in the worst case.

## Expansion

Proposition 1: on an assignment of a set $U \supseteq S^\ast$, the outputs $\mathcal N^\ast$ allows depend only on that assignment, because it fixes the value of $z$'s function; under the hypothesis all of them are observed, so $\mathcal N^\ast$ is consistent (sets of fewer than $k$ genes containing $S^\ast$ inherit this from their supersets). If $\mathcal N$ is consistent with regulator set $S$ for $z$, take $U = S \cup S^\ast$ (at most $2K$ genes, enlarged to $k$ genes): every assignment of $U$ occurs, its observed outputs are exactly those $\mathcal N^\ast$ allows, and by consistency they are exactly those $\mathcal N$ allows, so $\mathcal N$ and $\mathcal N^\ast$ allow the same outputs on every input pattern. (Consistency must be read at this subset level: per full input pattern on $V$, a pattern seen once with $g = 1$ shows one output while the relation allows both, so even the true network would be inconsistent; per assignment of a network's own inputs, with samples pooled, uniqueness fails, since for the truth $z = x_1 \wedge x_2$ by similarity the prerequisite $x_1 \prec z$ reproduces the pooled outputs. Under the weaker reading of consistency, every observed pair merely allowed, uniqueness fails: if $g \sim z$ holds, $g \prec z$ also allows every sample.)

Proposition 2: write $q = 2^{-k} \ge 2^{-2K}$. The sub-assignment appears exactly $t$ times with probability $\binom{m}{t}q^{t}(1-q)^{m-t}$. Because $U \supseteq S^\ast$, the assignment fixes the value of $z$'s function, so at each appearance the output of $z$ is either forced or a fair coin independent of everything else. With $t \ge 1$ appearances, the chance that the allowed outputs do not all occur is therefore at most $(1/2)^{t-1}$ (for output probability $r$ the same argument gives the bound $2(1 - 2^{-2K}\min(r, 1-r))^m$), and with $t = 0$ it is $1$. Summing,

$$(1-q)^m + \sum_{t=1}^{m}\binom{m}{t}q^t(1-q)^{m-t}\Big(\tfrac12\Big)^{t-1} = 2\Big(1-\frac q2\Big)^m - (1-q)^m \le 2\Big(1 - \frac{1}{2^{2K+1}}\Big)^m .$$

For a set $U$ that omits a regulator, the output at an appearance depends on genes outside $U$ and can be $1$ with probability far below $1/2$, which is where the bound fails.

Theorem 1: a union bound over the $n$ targets, the at most $n^{2K}$ sets $U$ of $k$ genes containing each target's regulators, and the at most $2^{2K}$ assignments bounds the failure probability of Proposition 1's condition by $n\cdot 2^{2K}n^{2K}\cdot 2(1 - 2^{-(2K+1)})^m$. This is below $p$ once

$$m > \ln 2\cdot 2^{2K+1}\Big(2K + 1 + (2K+1)\log n + \log\frac1p\Big)$$

(logarithms base $2$), and $p = n^{-\alpha}$ gives the stated order.

Theorem 2 is a counting bound. There are $\Omega(n^K)$ choices of inputs per node, $2^{2^K}$ Boolean functions and $3$ relations, hence $\Omega\big((2^{2^K}n^K\cdot3)^n\big)$ networks, while one input pattern has at most $2^n$ distinguishable outputs. Identification therefore needs at least $\log_{2^n}\big((2^{2^K}n^K\cdot 3)^n\big) = 2^K + K\log_2 n + \log_2 3$ pairs. Both bounds have the same form as for classical Boolean networks: the extra prerequisite relations cost only constant factors.

## Depends on

- [Time-delay Boolean network](time-delay-boolean-network.md)
- [Noise-free consistency of basic relations](noise-free-consistency-of-basic-relations.md)
- [p-score of a basic relation](p-score-of-a-basic-relation.md)

## Sources

- T.-H. Chueh, H. H.-S. Lu, "Inference of biological pathway from gene expression profiles by time delay boolean networks", PLoS ONE 7(8) (2012) e42095, section Theoretical Results: Proposition 1, Proposition 2, Theorem 1 and Theorem 2 with their proofs, <https://doi.org/10.1371/journal.pone.0042095>, PMCID PMC3432056.
- T. Akutsu, S. Miyano, S. Kuhara, "Identification of genetic networks from a small number of gene expression patterns under the Boolean network model", Pacific Symposium on Biocomputing 4 (1999) 17–28, <https://doi.org/10.1142/9789814447300_0003>.
