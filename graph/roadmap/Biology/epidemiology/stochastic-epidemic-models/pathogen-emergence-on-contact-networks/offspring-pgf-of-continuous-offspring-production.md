# Offspring PGF of continuous offspring production

This page is about the continuous offspring-production model of the early stage of an epidemic. It is a multi-type branching process in which each infected individual produces new infections at constant rates until it recovers. The page asks for the joint law of the numbers of offspring of each type that one infected individual produces.

Consider a multi-type branching process with types $i = 1, \dots, n$. An individual of type $i$ stays infectious for an $\mathrm{Exp}(\gamma)$ time, where $\gamma > 0$ is the recovery rate. During that time it produces type-$j$ infections at constant rate $r_{ij} \ge 0$. Write $\Lambda_i = \sum_j r_{ij}$ and $R_{ij} = r_{ij}/\gamma$ (the mean number of type-$j$ offspring). The offspring vector of a type-$i$ individual is $(N_{i1}, \dots, N_{in})$, where $N_{ij}$ is the number of type-$j$ infections it produces while infectious, and its total number of offspring is $N_i = \sum_j N_{ij}$. The probability generating function of the offspring vector is $F_i(\mathbf s) = \mathbb E\bigl[\prod_j s_j^{N_{ij}}\bigr]$ for $\mathbf s = (s_1, \dots, s_n) \in [0,1]^n$. A random variable is geometric on $\{0, 1, 2, \dots\}$ with parameter $p \in [0,1)$ when it equals $m$ with probability $p^m(1-p)$ for each $m \ge 0$; its mean is $p/(1-p)$.

**Lemma.** The probability generating function of the offspring vector of a type-$i$ individual is
$$F_i(\mathbf s) = \frac{\gamma}{\gamma + \sum_j r_{ij}(1 - s_j)} = \frac{1}{1 + \sum_j R_{ij}(1 - s_j)}, \qquad \mathbf s \in [0,1]^n .$$
The total number of offspring $N_i$ is geometric on $\{0, 1, 2, \dots\}$ with mean $\sum_j R_{ij}$ (it is $0$ almost surely when $\Lambda_i = 0$). When $\Lambda_i > 0$, given the total the types are multinomial with probabilities $r_{ij}/\Lambda_i$.

## Depends on

- [Generation sizes of the branching process](../branching-process-approximation-of-early-epidemi/bp-size.md)

## Proof depends on

None.

## Expansion

While infectious, the individual faces competing exponential clocks: recovery at rate $\gamma$ and infection of type $j$ at rate $r_{ij}$. Each event is recovery with probability $\gamma/(\gamma + \Lambda_i)$, and otherwise an infection of type $j$ with probability $r_{ij}/(\gamma + \Lambda_i)$. By memorylessness, each event is independent of the past. The offspring sequence is therefore a run of independent type draws stopped at the first recovery. Its generating function is $\sum_{m \ge 0}\bigl(\sum_j \tfrac{r_{ij}}{\gamma+\Lambda_i}s_j\bigr)^m \tfrac{\gamma}{\gamma+\Lambda_i}$, a geometric series that sums to $F_i$. This model matches event-driven stochastic simulations of SIS and SIR epidemics, unlike burst models with a fixed offspring law.

## Sources

- G. E. Leventhal, A. L. Hill, M. A. Nowak, S. Bonhoeffer, "Evolution and emergence of infectious diseases in theoretical and real-world networks", Nature Communications 6 (2015) 6101, Methods, section "Branching process calculations for disease emergence in networks" (the PGF $F_i(\mathbf s)$ and the multinomial offspring distribution), <https://doi.org/10.1038/ncomms7101> (PMC4335509).
