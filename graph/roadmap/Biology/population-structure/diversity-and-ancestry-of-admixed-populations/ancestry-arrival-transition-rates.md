# Transition rates between ancestry–arrival states

**Lemma (Gravel, arXiv v2, p. 12, equation (2)).** Consider the infinite-population Markovian Wright–Fisher migration model without drift, with position measured in Morgans. Let $T\ge 1$ be an integer. Generations run backward from the present, generation $0$, to the first migration generation $T-1$. Let $\mathcal P$ be the finite set of source populations. For each $q\in\mathcal P$ and $s\in\{0,\ldots,T-1\}$, let $m_q(s)\ge 0$ be the fraction replaced by migrants from source $q$ in generation $s$. The total replacement fraction is $m(s)=\sum_{r\in\mathcal P}m_r(s)\le 1$, with $m(T-1)=1$.

For distinct states $(p,t)$ and $(q,u)$ with $p,q\in\mathcal P$ and $t,u\in\{0,\ldots,T-1\}$, the first coordinate is ancestry and the second is arrival generation. While the lineage is in state $(p,t)$, downstream recombinations occur as independent Poisson processes of rate $1$ per Morgan, one for gamete formation in each generation $\tau\in\{1,\ldots,t-1\}$. Generation $0$ is excluded because the sample is somatic, and generation $t$ is excluded because recombination within first-generation migrants does not switch ancestry. There are no eligible generations when $t<2$. At a recombination in generation $\tau$, the downstream state is obtained by tracing a lineage drawn independently of the upstream states from the post-migration population at generation $\tau+1$. At each reached generation $s$, the trace stops at a migrant arrival from source $r$ with probability $m_r(s)$ for each $r\in\mathcal P$, or continues to generation $s+1$ with probability $1-m(s)$, with independent draws across generations.

The transition rate per Morgan is

$$
Q((p,t),(q,u))=m_q(u)\sum_{\tau=1}^{\min(t,u)-1}\prod_{s=\tau+1}^{u-1}(1-m(s)).
$$

An empty product is $1$, and a sum with upper limit below $1$ is $0$.

## Expansion

For $t\ge 2$, the next downstream recombination has rate $t-1$ per Morgan, and its generation is uniform on $\{1,\ldots,t-1\}$. Average the conditional destination probability over these generations and multiply by $t-1$. Only generations $\tau<u$ contribute. When $t<2$ there is no eligible recombination generation. The formula includes transitions with $p=q$ and $t\ne u$: these change the Markov state without changing the ancestry.

## Proof depends on

- [Destination ancestry and arrival time after recombination](recombination-destination-ancestry-and-arrival.md)

## Sources

- S. Gravel, *Population genetics models of local ancestry* (2012), <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, arXiv v2, “Tract length distribution,” p. 10, for the eligible generations; “General incoming migration in the absence of drift,” pp. 11–12, for the recombination and destination laws preceding equation (2) and the rate in equation (2). Fig. 3(c), p. 10, illustrates transitions between states of the same ancestry.
