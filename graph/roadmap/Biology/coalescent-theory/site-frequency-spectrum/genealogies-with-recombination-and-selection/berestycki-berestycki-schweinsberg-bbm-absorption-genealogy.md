# Berestycki-Berestycki-Schweinsberg theorem: genealogy of branching Brownian motion with absorption is Bolthausen-Sznitman

In near-critical branching Brownian motion with absorption, the genealogy of a sample taken at time $(\log N)^3t$, with time scaled by $(\log N)^3/(2\pi)$, converges to the Bolthausen-Sznitman coalescent.

For each $N$, consider branching Brownian motion with absorption: particles follow standard Brownian motions with drift $-\mu$, each particle splits into two at rate $1$, and particles are killed on reaching $0$, where $\mu = \sqrt{2 - 2\pi^2/(\log N + 3\log\log N)^2}$, so $\mu \to \sqrt2$. With $L = (\log N + 3\log\log N)/\sqrt2$, $Z_N(t) = \sum_ie^{\mu X_i(t)}\sin(\pi X_i(t)/L)\mathbf 1\{X_i(t) \le L\}$ and $Y_N(t) = \sum_ie^{\mu X_i(t)}$ over the particles alive at time $t$, assume that $Z_N(0)/(N(\log N)^2)$ converges in distribution to a probability law $\nu$ on $[0,\infty)$ with $\nu(\{0\}) = 0$, and that $Y_N(0)/(N(\log N)^3) \to 0$ in probability. Fix $t \gt 0$ and $n \ge 2$; on the event that at least $n$ particles are alive at time $(\log N)^3t$, whose probability tends to $1$, sample $n$ of them uniformly, and for $0 \le s \le 2\pi t$ let $\Pi_N(s)$ be the partition in which $i \sim j$ if the sampled particles $i$ and $j$ have a common ancestor at time $(t - s/(2\pi))(\log N)^3$.

**Theorem (Berestycki, Berestycki and Schweinsberg, 2013, Theorem 3).** As $N \to \infty$,

$$
\bigl(\Pi_N(s)\bigr)_{0 \le s \le 2\pi t} \xrightarrow{\ \mathrm{fdd}\ } \bigl(\Pi(s)\bigr)_{0 \le s \le 2\pi t},
$$

where $\Pi$ is the Bolthausen-Sznitman coalescent on $\{1,\dots,n\}$, in which each $k$ of $b$ blocks merge at rate $\int_0^1 y^{k-2}(1-y)^{b-k}dy$. Under the same assumptions without the condition $\nu(\{0\}) = 0$ (their Theorem 2), the finite-dimensional distributions of $(M_N((\log N)^3t)/(2\pi N))_{t \gt 0}$, where $M_N$ is the number of particles, converge to those of the continuous-state branching process with mechanism $\Psi(u) = au + 2\pi^2u\log u$ started from $\nu$, for some $a \in \mathbb R$; one unit of coalescent time corresponds to $(\log N)^3/(2\pi)$ units of real time.

## Depends on

- [Merger rates of the Bolthausen–Sznitman coalescent](../../coalescents/merger-rate-volume.md)
- [Branching Mechanism](../../../../Probability/branching-processes/superprocesses/branching-mechanism.md)

## Proof depends on

- [The genealogy of α-stable branching is a time-changed Beta-coalescent](../../partition-valued-kingman-coalescent/alpha-stable-csbp-genealogy-is-a-time-changed-be.md)
- [Poisson construction of the Λ-coalescent](../../coalescents/poisson-construction-of-lambda-coalescents.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Branching Brownian motion with absorption, Kesten's critical drift $\sqrt2$, the near-critical drift $\mu$ and the admissible initial configurations.
2. Estimates for the number of particles in a strip through the density $e^{\mu x}\sin(\pi x/L)$, and the role of rare particles reaching distance about $(\log N + 3\log\log N)/\sqrt2$.
3. Convergence of the rescaled population size to Neveu's branching process and identification of the genealogy as the Bolthausen-Sznitman coalescent.

## Sources

- [Berestycki, Berestycki and Schweinsberg, *The genealogy of branching Brownian motion with absorption*, The Annals of Probability (2013)](https://doi.org/10.1214/11-AOP728)
