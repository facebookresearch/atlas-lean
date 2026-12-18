# Gravel and Steel's theorem on the existence and abundance of ghost ancestors in biparental populations

In the biparental Wright-Fisher genealogy of $N$ individuals, an ancestor of everyone who left no genetic material appears within $c\log_2N$ generations for every $c \gt 1$, and far back almost every individual is genetically absent.

Consider the biparental Wright-Fisher genealogy: each generation has $N$ individuals, each choosing two parents uniformly at random from the previous generation, independently across individuals and generations. Each individual receives one copy of each chromosome from each parent, the transmitted copy being formed by a Markovian copying process that switches between the parent's two copies at rate $1$ per Morgan. A ghost ancestor is a genealogical ancestor of at least one present individual that contributes no genetic material to the present generation; a super-ghost is a ghost that is a genealogical ancestor of every present individual. Let $\rho \in (0,1)$ solve $\rho = e^{-2+2\rho}$.

**Theorem (Gravel and Steel, 2015).** For every $c \gt 1$, the probability that a super-ghost exists within $c\log_2N$ generations of the present tends to $1$ as $N \to \infty$. For a genome of finitely many base pairs, if $q(N,T)$ and $q'(N,T)$ are the probabilities that a uniformly chosen individual $T$ generations ago contributes nothing genetically, respectively is a super-ghost, then

$$
\lim_{N \to \infty}\lim_{T \to \infty}q(N,T) = 1, \qquad \lim_{N \to \infty}\lim_{T \to \infty}q'(N,T) = 1 - \rho \approx 0.7968.
$$

The order of limits matters: taking $N \to \infty$ first would make it impossible to be an ancestor of the whole population. The proofs combine Chang's results that the first common ancestor of everyone appears after about $\log_2N$ generations and that all individuals with descendants are common ancestors after about $1.7698\log_2N$ generations with the observation that a lineage with a single descendant over $G$ generations transmits at most about $GL + C$ blocks along $2^G$ pedigree paths, for a genome of $C$ chromosomes and length $L$ Morgans.

## Depends on

- [Genealogies within a fixed pedigree](../../../coalescent-theory/structured-coalescent/fixed-pedigree-versus-averaged-genealogy.md)
- [Genome-wide IBD sharing between distant relatives](../../../quantitative-genetics/gene-dropping-and-identity-by-descent/genome-wide-ibd-sharing-between-distant-relatives.md)

## Proof depends on

- [Extinction probability of a Galton–Watson process](../../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)
- [Thinning of a Poisson process](../../../../Probability/point-processes/poisson-processes/thinning.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The biparental genealogy, Chang's asymptotics for common ancestors, and the survival probability $1 - \rho$ of the Poisson(2) branching process.
2. Existence of ghosts: an individual with a single descendant for $G$ generations leaves genetic material along at most about $GL + C$ of its $2^G$ pedigree paths, so with positive probability it leaves none.
3. Upgrading ghosts to super-ghosts within $c\log_2N$ generations, and fixation at each of finitely many sites for the long-time limits.

## Sources

- [Gravel and Steel, *The existence and abundance of ghost ancestors in biparental populations*, Theoretical Population Biology (2015)](https://doi.org/10.1016/j.tpb.2015.02.002)
