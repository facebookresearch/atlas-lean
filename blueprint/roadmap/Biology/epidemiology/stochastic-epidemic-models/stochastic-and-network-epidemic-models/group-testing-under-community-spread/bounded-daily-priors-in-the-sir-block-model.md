# Bounded daily priors in the SIR block model

This page concerns daily testing during an epidemic that spreads through communities. It asks under which conditions on the transmission and initial infection probabilities the daily infection probabilities stay at most one half and stay within a constant ratio of each other.

**Setting.** In the discrete-time SIR stochastic block model, a population of $N$ people is partitioned into communities of size $C$, with $N/C$ an integer. On each day each person is susceptible, infected or recovered. Initially each person is infected with probability $p_{\rm init}$. On each day, each infected person who is not isolated infects each susceptible member of their own community with probability $q_1$, and each susceptible person in another community with probability $q_2$, independently. Tests are given each day, their results arrive the next day, and people who test positive are isolated. Let $I_j^{(t)}$ be the number of new infections in community $j$ on day $t$. Given these numbers for day $t-1$, a person in community $j$ who was susceptible at the end of day $t-1$ is infected on day $t$, independently of the others, with probability
$$p_j^{(t)}=1-(1-q_1)^{I_j^{(t-1)}}(1-q_2)^{\sum_{j'\ne j}I_{j'}^{(t-1)}},$$
and $p_j^{(0)}=p_{\rm init}$. These are the infection probabilities of day $t$, and the vector of them over all individuals is the prior vector of day $t$. Write $p_{\max}^{(t)}=\max_jp_j^{(t)}$ and $p_{\min}^{(t)}=\min_jp_j^{(t)}$. A prior vector is **$\eta$-bounded** if its largest entry divided by its smallest entry is at most $\eta$, that is, $p_{\max}^{(t)}/p_{\min}^{(t)}\le\eta$.

**Theorem.** In a discrete-time SIR stochastic block model with $N$ people in communities of size $C$, within- and between-community daily transmission probabilities $q_1,q_2$ and initial infection probability $p_{\rm init}$: if $p_{\rm init}\le\tfrac12$, $q_1\le(1-1/\sqrt2)/C$ and $q_2\le(1-1/\sqrt2)/N$, then every day's infection probabilities stay $\le\tfrac12$, and if $q_2\le q_1$ and $q_1/q_2\le\eta$, each day's prior vector is $\eta$-bounded.

The hypothesis $q_2\le q_1$ is needed. Suppose that the infections of the previous day are only in community 1 and that $q_1=q_2/2$, so that $q_1/q_2\le\eta=1$. Then, as $q_2\to0$, the ratio of the priors outside community 1 to those inside tends to $2>\eta$.

**Remark.** With the bound on [Nonadaptive test lower bound for unequal priors](nonadaptive-test-lower-bound-for-unequal-priors.md), identifying every new infection each day needs $\Omega(\min\{N,N\bar p_t\log N\})$ tests on day $t$. Here $\bar p_t$ is the mean of the priors of day $t$. This lower bound falls below $N$ (complete testing) only while the daily infection probabilities are $o(1/\log N)$, that is, of smaller order than $1/\log N$.

## Expansion

Community structure keeps the daily priors within a constant ratio, so the lower bound on the number of tests can be stated in terms of the mean infection probability. The dynamic testing schemes of the source exploit community correlations to approach it.

## Sources

- Sundara Rajan Srinivasavaradhan, Pavlos Nikolopoulos, Christina Fragouli and Suhas Diggavi, "Dynamic group testing to control and monitor disease progression in a population", arXiv:2106.10765 (2021), Theorem 3 and its proof, and Section III-B (the SIR stochastic block model), <https://doi.org/10.48550/arXiv.2106.10765>.
