# Hénard's fixation line of Lambda-coalescents and its hitting-time duality with the block-counting process

In the lookdown construction of a $\Lambda$-coalescent, the fixation line has negative-binomial-type jump rates, and its hitting times have the same laws as the partial depths of the $n$-coalescent.

Let $\Lambda$ be a probability measure on $[0,1]$ with $\Lambda(\{0\}) = \Lambda(\{1\}) = 0$, and consider the lookdown model driven by a Poisson point measure of intensity $dt\,x^{-2}\Lambda(dx)$. For $j \ge 1$ let $\{1,\dots,L_j(t)\}$ be the connected component containing $1$ of the set of levels at time $t$ that descend from the levels $1,\dots,j$ at time $0$. For $1 \le j \le n$ let $\tau^n_j = \inf\{t : X^n(t) \le j\}$, where $X^n$ is the block count of the $n$-coalescent, and $\alpha^n_j = \inf\{t : L_j(t) \ge n\}$.

**Theorem (Hénard, 2015).** $(L_j(t))_{t \ge 0}$ is a Markov chain that jumps from $i$ to $j \gt i$ at rate

$$
\tilde\Gamma_{i,j} = \binom{j}{j-i+1}\int_{[0,1]} x^{j-i-1}(1-x)^{i}\,\Lambda(dx), \qquad \tau^n_j \overset{d}{=} \alpha^n_j \quad (1 \le j \le n).
$$

Equivalently $P(X^n(t) \le j) = P(L_j(t) \ge n)$ for all $t \ge 0$. Moreover the rate at which the fixation line jumps from $i$ to a level at least $j$ equals the rate at which the block count jumps from $j$ to at most $i$ blocks. The coalescent comes down from infinity if and only if the fixation line started from $1$ reaches infinity in finite time.

## Depends on

- [Infinite lookdown, de Finetti limit and the Λ-Fleming–Viot process](../../coalescents/infinite-lookdown-de-finetti-limit-and-lambda-fl.md)
- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)

## Proof depends on

- [Poisson construction of the Λ-coalescent](../../coalescents/poisson-construction-of-lambda-coalescents.md)
- [The first n lookdown levels have Kingman's coalescent as genealogy](../../coalescents/finite-level-lookdown-chain-and-its-embedded-lam.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The lookdown model, its reproduction events and the definition of the fixation line.
2. Computation of the rates $\tilde\Gamma_{i,j}$ by counting the sets of $j-i+1$ chosen levels among $1,\dots,j$ with level $j+1$ unchosen.
3. The coupling of the coalescent and the fixation line in the lookdown model giving $\{\tau^n_j \gt t\} = \{\alpha^n_j \gt t\}$, and the identity of the aggregated rates.

## Sources

- [Hénard, *The fixation line in the Lambda-coalescent*, The Annals of Applied Probability (2015)](https://doi.org/10.1214/14-aap1077)
