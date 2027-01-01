# Impossibility of weak recovery below the Kesten-Stigum threshold

Below the Kesten–Stigum threshold $(a-b)^2<2(a+b)$, the sparse two-community block model cannot be told apart from an Erdős–Rényi graph with probability tending to one, and no estimator correlates with the communities.

**Theorem (Mossel–Neeman–Sly).** Let $G\sim\mathcal G(n,a/n,b/n)$ be the sparse two-community stochastic block model: vertices receive i.i.d. uniform labels $\sigma_v\in\{+1,-1\}$, and pairs are joined independently with probability $a/n$ if their labels agree and $b/n$ otherwise, with constants $a,b>0$. Let $\mathcal G(n,d/n)$ with $d=(a+b)/2$ be the Erdős–Rényi graph of the same average degree. If

$$
(a-b)^2<2(a+b),
$$

then:

1. the laws of $\mathcal G(n,a/n,b/n)$ and $\mathcal G(n,d/n)$ are mutually contiguous, so no test distinguishes them with probability tending to one;
2. for any two fixed distinct vertices $u\ne v$, $\mathbb P(\sigma_u=\sigma_v\mid G)\to\tfrac12$ in probability, so no estimator recovers a partition positively correlated with $\sigma$ (weak recovery is impossible).

## Expansion

Couple the local neighborhood of a vertex in the block model with a Galton–Watson tree with Poisson$(d)$ offspring carrying a broadcast process with flip probability $b/(a+b)$; below the Kesten–Stigum bound, root reconstruction on this tree is impossible, which gives part 2 once one shows that the graph outside the explored neighborhood adds asymptotically no information about the root beyond the labels on its boundary. For part 1, compute the second moment of the likelihood ratio via small subgraph conditioning: express it through counts of short cycles, whose joint law is asymptotically Poisson under both models, and verify the variance condition exactly when $(a-b)^2<2(a+b)$.

## Depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)
- [The Kesten–Stigum theorem](../../../../Probability/branching-processes/galton-watson-process/kesten-stigum-l-log-l-criterion.md)

## Proof depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)
- [The Kesten–Stigum theorem](../../../../Probability/branching-processes/galton-watson-process/kesten-stigum-l-log-l-criterion.md)

## Sources

- E. Mossel, J. Neeman and A. Sly, *Reconstruction and estimation in the planted partition model*, Probability Theory and Related Fields 162(3–4) (2015), main theorems on non-reconstruction and contiguity. <https://doi.org/10.1007/s00440-014-0576-6>
