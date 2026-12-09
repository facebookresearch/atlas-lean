# Dobrushin contraction for random-scan and systematic-scan Gibbs samplers

For a $d$-coordinate Gibbs sampler, column-sum Dobrushin contraction ($\alpha' < 1$) implies random-scan Hamming $W_1$ contraction by $1 - (1 - \alpha')/d$, while row-sum contraction ($\alpha < 1$) implies systematic-scan $\ell_\infty$ disagreement contraction by $\alpha$.

Let $\pi$ be a probability distribution on a finite product space $\Omega = \prod_{i=1}^d \Omega_i$ ($d \ge 1$), and let $C = (C_{ij})_{1 \le i,j \le d}$ be its Dobrushin interdependence matrix, where

$$
C_{ij} := \sup_{x, y \in \Omega : \, x_k = y_k \, \forall k \ne j} \|\pi_i(\cdot \mid x_{-i}) - \pi_i(\cdot \mid y_{-i})\|_{\mathrm{TV}} \qquad (i \ne j), \qquad C_{ii} := 0.
$$

Define the row-sum norm $\alpha := \max_{1 \le i \le d} \sum_{j=1}^d C_{ij}$ and the column-sum norm $\alpha' := \max_{1 \le j \le d} \sum_{i=1}^d C_{ij}$.

1. (Random-scan Gibbs) Let $P_{\mathrm{RS}} = \frac{1}{d} \sum_{i=1}^d P_i$ update a uniformly random coordinate from its full conditional. If $\alpha' < 1$, one step contracts the Hamming $W_1$ metric $d_H(x, y) = \sum_{i=1}^d \mathbf{1}_{x_i \ne y_i}$ by a factor at most $1 - (1 - \alpha') / d$, yielding $t_{\mathrm{mix}}(\varepsilon) \le \lceil \frac{d}{1 - \alpha'} \log(d / \varepsilon) \rceil$ for every $\varepsilon \in (0, 1)$.
2. (Systematic-scan Gibbs) Let $P_{\mathrm{SS}} = P_1 P_2 \cdots P_d$ update coordinates in fixed order. If $\alpha < 1$, one full sweep contracts the coordinatewise disagreement vector $u \in [0, 1]^d$ in $\ell_\infty$ norm by at most $\alpha$, and $t_{\mathrm{mix}}^{\mathrm{SS}}(\varepsilon) \le \lceil \frac{1}{1 - \alpha} \log(d / \varepsilon) \rceil$ sweeps for every $\varepsilon \in (0, 1)$.

## Proof sketch

Couple two chains at each single-site update $P_i$ using the maximal coupling of the conditionals $\pi_i(\cdot \mid X_{-i})$ and $\pi_i(\cdot \mid Y_{-i})$. By the triangle inequality for total variation along coordinate flips, the disagreement probability after updating site $i$ is bounded by $\sum_{j=1}^d C_{ij} \mathbf{1}_{X_j \ne Y_j}$. Summing over $i$ with uniform weights $1/d$ gives the random-scan contraction $1 - (1 - \alpha')/d$ via path coupling; iterating the triangular Gauss–Seidel recursion across $i = 1, \dots, d$ gives the systematic-scan $\ell_\infty$ contraction bound $\alpha$.

## Depends on

- [Systematic-scan Gibbs sampler](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/gibbs-sweep.md)
- [Detailed balance for a Gibbs update](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/gibbs-detailed-balance.md)
- [Dobrushin interdependence matrix and contraction constant](../../../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/dobrushin-interdependence-matrix.md)
- [Bubley-Dyer path coupling theorem](../../../mixing-time-bounds/coupling-and-total-variation-mixing/path-coupling-theorem.md)
- [Maximal couplings realize statistical distance](../../../../foundations/statistical-distance-and-couplings/maximal-coupling-theorem.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Systematic-scan Gibbs sampler](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/gibbs-sweep.md)
- [Dobrushin interdependence matrix and contraction constant](../../../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/dobrushin-interdependence-matrix.md)
- [Dobrushin's uniqueness theorem for Gibbs specifications](../../../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/dobrushin-uniqueness-theorem.md)
- [Bubley-Dyer path coupling theorem](../../../mixing-time-bounds/coupling-and-total-variation-mixing/path-coupling-theorem.md)
- [Maximal couplings realize statistical distance](../../../../foundations/statistical-distance-and-couplings/maximal-coupling-theorem.md)
- [Markovian couplings bound total-variation mixing](../../../mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)

## Sources

- M. Dyer, L. A. Goldberg, and M. Jerrum, *Matrix norms and rapid mixing for spin systems*, Annals of Applied Probability 19(1) (2009), 71–107, Theorem 2.1 and Corollary 2.2, [DOI:10.1214/08-AAP532](https://doi.org/10.1214/08-AAP532).
- T. P. Hayes, *A simple condition implying rapid mixing of single-site dynamics on spin systems*, in Proceedings of the 47th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2006), 39–46, [DOI:10.1109/FOCS.2006.6](https://doi.org/10.1109/FOCS.2006.6).
