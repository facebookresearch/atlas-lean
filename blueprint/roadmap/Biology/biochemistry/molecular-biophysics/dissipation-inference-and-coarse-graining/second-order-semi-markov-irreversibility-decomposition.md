# Irreversibility decomposition of second-order semi-Markov processes

Lifting a second-order semi-Markov process to directed state pairs $[ij]$ yields a trajectory relative entropy decomposition over consecutive state triplets $i \to j \to k$, whose affinity term on a nearest-neighbor ring is proportional to the stationary net current.

**Setting.** Consider a continuous-time jump second-order semi-Markov process on a finite set of observed sites, where the transition-time density out of site $j$ depends on the previously visited site $i$. Lift to the finite set of allowed directed edge states $\alpha = [ij]$, assumed closed under time reversal $\tilde\alpha = [ji]$, so that the lifted process satisfies the hypotheses of [finite-state semi-Markov jump process and trajectory relative entropy](finite-state-semi-markov-jump-process.md): transition-time densities $\psi_{[jk], [ij]}(t)$ (nonzero only when the target pair starts at $j$) yield jump probabilities $p([ij] \to [jk]) = \int_0^\infty \psi_{[jk], [ij]}(t)\,dt$ summing to $1$ over $k$, finite positive mean residence times $\tau_{[ij]}$, conditional waiting-time densities $\psi(t \mid [ij] \to [jk])$, an irreducible embedded pair chain with unique stationary visit distribution $R_{[ij]}$, mean step duration $T = \sum_{[ij]} \tau_{[ij]} R_{[ij]} > 0$, and stationary triplet probability $p(ijk) = R_{[ij]} p([ij] \to [jk])$. Assume $p([ij] \to [jk]) > 0 \iff p([kj] \to [ji]) > 0$ and that every allowed triplet has finite waiting-time divergence

$$
D\big[\psi(\cdot \mid [ij] \to [jk]) \,\big\|\, \psi(\cdot \mid [kj] \to [ji])\big] < \infty.
$$

For a forward $n$-jump lifted trajectory $\gamma$ with steps $(\alpha_k \to \alpha_{k+1}, t_k)$ ($k = 1, \dots, n$) where $\alpha_k = [i_{k-1} i_k]$, the backward trajectory spends waiting time $t_k$ in the shifted reversed state $\tilde\alpha_{k+1} = [i_{k+1} i_k]$ before jumping to $\tilde\alpha_k = [i_k i_{k-1}]$, giving conditional trajectory densities

$$
P(\gamma) = \prod_{k=1}^n \psi_{\alpha_{k+1}, \alpha_k}(t_k), \qquad P(\tilde\gamma) = \prod_{k=1}^n \psi_{\tilde\alpha_k, \tilde\alpha_{k+1}}(t_k).
$$

Define the per-jump and per-time relative entropy rates

$$
\delta S_{\mathrm{KLD}} = \lim_{n \to \infty} \frac{1}{n}\,\mathbb{E}_{P(\gamma)}\!\left[\ln\frac{P(\gamma)}{P(\tilde\gamma)}\right], \qquad \dot S_{\mathrm{KLD}} = \frac{\delta S_{\mathrm{KLD}}}{T},
$$

averaging over stationary initial edge states $\alpha_1 = [i_0 i_1]$ with weight $R_{[i_0 i_1]}$.

**Theorem.**

1. *Triplet decomposition.* In the stationary regime, $\delta S_{\mathrm{KLD}}$ exists and $\dot S_{\mathrm{KLD}}=\dot S_{\mathrm{aff}}+\dot S_{\mathrm{WTD}}$, where

    $$
    \dot S_{\mathrm{aff}} = \frac{1}{T} \sum_{i, j, k} p(ijk)\ln\frac{p([ij] \to [jk])}{p([kj] \to [ji])},
    $$

    $$
    \dot S_{\mathrm{WTD}} = \frac{1}{T} \sum_{i, j, k} p(ijk)\,D\big[\psi(\cdot \mid [ij] \to [jk]) \,\big\|\, \psi(\cdot \mid [kj] \to [ji])\big] \ge 0,
    $$

    summing over all allowed triplets with $p(ijk) > 0$.

2. *Nearest-neighbor ring specialization.* Suppose the observed sites form a ring $\{1, \dots, N\}$ with $N \ge 3$ (indices taken modulo $N$) in which every jump is to a nearest neighbor $i \to i \pm 1 \pmod N$, and assume every clockwise continuation has $p([i, i+1] \to [i+1, i+2]) > 0$ (so by the support condition every counterclockwise continuation also has $p([i+2, i+1] \to [i+1, i]) > 0$ and all $2N$ directed edge states are present). Then the stationary edge current $J^{\mathrm{ss}} = R_{[i, i+1]} - R_{[i+1, i]}$ is independent of $i$, satisfies $p(i, i+1, i+2) - p(i+2, i+1, i) = J^{\mathrm{ss}}$ for every $i$, and

    $$
    \dot S_{\mathrm{aff}} = \frac{J^{\mathrm{ss}}}{T} \ln\frac{\prod_{i=1}^N p([i, i+1] \to [i+1, i+2])}{\prod_{i=1}^N p([i+2, i+1] \to [i+1, i])}.
    $$

    In particular, $\dot S_{\mathrm{aff}} = 0$ whenever $J^{\mathrm{ss}} = 0$.

## Depends on

- [Finite-state semi-Markov jump process and trajectory relative entropy](finite-state-semi-markov-jump-process.md)

## Proof depends on

- [Single-jump log-likelihood splitting for semi-Markov densities](single-jump-log-likelihood-splitting-lemma.md)

## Proof sketch

Applying [single-jump log-likelihood splitting for semi-Markov densities](single-jump-log-likelihood-splitting-lemma.md) to each ratio $\psi_{\alpha_{k+1}, \alpha_k}(t_k)$ over $\psi_{\tilde\alpha_k, \tilde\alpha_{k+1}}(t_k)$ in $\ln(P(\gamma)/P(\tilde\gamma))$ under stationary initialization yields

$$
\delta S_{\mathrm{KLD}} = \sum_{\alpha, \beta} p_{\beta\alpha} R_\alpha \ln\frac{p_{\beta\alpha}}{p_{\tilde\alpha\tilde\beta}} + \sum_{\alpha, \beta} p_{\beta\alpha} R_\alpha D\big[\psi(\cdot \mid \alpha \to \beta) \,\big\|\, \psi(\cdot \mid \tilde\beta \to \tilde\alpha)\big].
$$

Substituting $\alpha = [ij]$, $\beta = [jk]$, $\tilde\alpha = [ji]$, $\tilde\beta = [kj]$, and $p_{\beta\alpha} R_\alpha = p(ijk)$, then dividing by $T$, gives part 1. On a nearest-neighbor ring of $N \ge 3$ sites with all forward and backward continuations positive, reversal triplets $(i, j, i)$ satisfy $p([ij] \to [ji])/p([ij] \to [ji]) = 1$ and contribute $0$ to $\dot S_{\mathrm{aff}}$. For each contiguous triple $(i, i+1, i+2)$, stationarity of the edge chain gives $p(i, i+1, i+2) + p(i, i+1, i) = R_{[i, i+1]}$ and $p(i+2, i+1, i) + p(i, i+1, i) = R_{[i+1, i]}$, so

$$
p(i, i+1, i+2) - p(i+2, i+1, i) = R_{[i, i+1]} - R_{[i+1, i]} = J^{\mathrm{ss}}
$$

(constant around the ring by conservation of probability flow at every vertex). Pairing each clockwise triple $(i, i+1, i+2)$ with its counterclockwise reversal $(i+2, i+1, i)$ factors out $J^{\mathrm{ss}}/T$ and yields part 2.

## Sources

- I. A. Martínez, G. Bisker, J. M. Horowitz and J. M. R. Parrondo, "Inferring broken detailed balance in the absence of observable currents", *Nature Communications* 10(1) (2019), 3542, <https://doi.org/10.1038/s41467-019-11051-w> (open-access text in PMC6684597): section "Decimation of Markov chains and second-order semi-Markov processes" (Eqs. (5)–(6)) and Methods section "Second-order semi-Markov processes" (Eqs. (48)–(54)).
