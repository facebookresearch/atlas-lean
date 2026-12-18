# Schweinsberg's theorem that genealogies of rapidly adapting populations converge to the Bolthausen-Sznitman coalescent

In a Moran-type population of fixed size $N$ acquiring beneficial mutations, the genealogy of a sample, with time measured in units of $a_N = \log(s_N/\mu_N)/s_N$, converges to the Bolthausen-Sznitman coalescent.

Consider a population of fixed size $N$ in which each individual acquires beneficial mutations at rate $\mu_N$, an individual with $j$ mutations has fitness $\max\{0, 1 + s_N(j - M(t))\}$ where $M(t)$ is the population mean number of mutations, each individual dies at rate $1$, and the replacement's parent is chosen with probability proportional to fitness. Set $k_N = \log N/\log(s_N/\mu_N)$ and $a_N = \log(s_N/\mu_N)/s_N$, and assume (A1) $k_N/\log(1/s_N) \to \infty$, (A2) $k_N\log k_N/\log(s_N/\mu_N) \to 0$ and (A3) $s_Nk_N \to 0$. Fix $t \gt 0$, $T \gt t + 2$ and $n \ge 2$, sample $n$ individuals at time $a_NT$, and let $\Pi_N(u)$ be the partition in which $i \sim j$ if the sampled individuals $i$ and $j$ have the same ancestor at time $a_N(T-u)$.

**Theorem (Schweinsberg, 2017).** Under (A1)-(A3), $P(\Pi_N(1) = \{\{1\},\dots,\{n\}\}) \to 1$ and

$$
\bigl(\Pi_N(1+u)\bigr)_{0 \le u \le t} \xrightarrow{\ \mathrm{fdd}\ } \bigl(\Pi(u)\bigr)_{0 \le u \le t},
$$

where $\Pi$ is the Bolthausen-Sznitman coalescent on $\{1,\dots,n\}$. The assumptions are compatible: they imply $s_N \to 0$ and that $\mu_N$ tends to zero faster than any power of $s_N$ but more slowly than any power of $1/N$, and they hold for instance when $s_N = (\log N)^{-a}$ and $\log(s_N/\mu_N) = (\log N)^{\gamma}$ with $1/2 \lt \gamma \lt 1$ and $a \gt 1 - \gamma$.

## Depends on

- [Merger rates of the Bolthausen–Sznitman coalescent](../../coalescents/merger-rate-volume.md)
- [The finite-dimensional distribution of the Λ-coalescent](../../coalescents/lambda-fdd.md)

## Proof depends on

- [Poisson construction of the Λ-coalescent](../../coalescents/poisson-construction-of-lambda-coalescents.md)
- [Genealogy](../../../../Probability/branching-processes/galton-watson-process/genealogy.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The model, the scales $k_N$ and $a_N$, and the results on the travelling fitness distribution from the companion paper.
2. Heuristics: individuals near the nose of the fitness distribution found families that occupy a positive fraction of the population within time $a_N$.
3. Coupling of the families founded at the nose with a Poisson construction of the Bolthausen-Sznitman coalescent, and the absence of coalescence within the first unit of time.

## Sources

- [Schweinsberg, *Rigorous results for a population model with selection II: genealogy of the population*, Electronic Journal of Probability (2017)](https://doi.org/10.1214/17-EJP58)
