# KL-UCB comparison set

Let $S$ be an interval or a discrete subset of $\mathbb R$, and write $\mathcal M_1(S)$ for the probability laws
on $S$. Let $\mathcal D\subseteq\mathcal M_1(S)$ be a model of laws with finite means $m(\rho)$, and fix a map
$\Pi_{\mathcal D}:\mathcal M_1(S)\to\mathcal D$. For a real threshold $u$ and a real budget $\gamma>0$, define

$$
\mathcal C_{u,\gamma}=\left\{\nu\in\mathcal M_1(S):
    \exists\rho\in\mathcal D,\quad m(\rho)>u\quad\text{and}\quad
    \mathrm{KL}\big(\Pi_{\mathcal D}(\nu),\rho\big)\le\gamma\right\}.
$$

The candidate law must beat the threshold strictly, but its relative entropy cost may equal the budget.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Relative entropy of measures](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

None.

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper confidence bounds for optimal sequential allocation*, *The Annals of Statistics* 41(3) (2013), 1516–1541, [arXiv:1210.1136v4](https://arxiv.org/pdf/1210.1136v4) (reprint pagination), §3, p. 7 (model and map), and §3.1, (6), p. 9 (comparison set).
