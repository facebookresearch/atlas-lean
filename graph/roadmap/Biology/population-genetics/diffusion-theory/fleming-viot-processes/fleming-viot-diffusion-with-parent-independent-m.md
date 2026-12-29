# Fleming–Viot diffusion with parent-independent mutation

Let $E$ be a compact metric space, $\nu_0$ a probability measure on $E$ and $\theta > 0$. The Fleming–Viot process with parent-independent mutation at total rate $\theta/2$ to $\nu_0$ is the solution of the [Fleming–Viot martingale problem](fleming-viot-martingale-problem-solutions-satisf.md) on $\mathcal M_1(E)$ with the bounded mutation operator

$$B f(x) = \frac\theta2 \Bigl(\int_E f\, d\nu_0 - f(x)\Bigr), \qquad f \in C(E),$$

and the resampling part of the Fleming–Viot generator. It is [well-posed on a compact type space](fleming-viot-well-posedness-on-a-compact-type-sp.md). For a partition of $E$ into Borel sets $E_1, \dots, E_K$, the vector of masses $(\mu(E_1), \dots, \mu(E_K))$ is the [$K$-allele Wright–Fisher diffusion](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md) with parent-independent mutation, drift $\frac\theta2(\nu_i - z_i)$ with $\nu_i = \nu_0(E_i)$, and resampling coefficients $z_i(\delta_{ij} - z_j)$; for finite $E$ this is the [finite-type correspondence](finite-type-fleming-viot-k-allele-wright-fisher.md).

## Depends on

- [Finite-type Fleming–Viot and Wright–Fisher martingale problems](finite-type-fleming-viot-k-allele-wright-fisher.md)
- [Fleming-Viot well-posedness on a compact type space](fleming-viot-well-posedness-on-a-compact-type-sp.md)
- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)
- [The K-allele generator with parent-independent mutation](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)
- [Fleming–Viot martingale-problem solutions satisfy the moment hierarchy](fleming-viot-martingale-problem-solutions-satisf.md)

## Proof depends on

- [Bounded-rate jump generators, including parent-independent mutation](../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/bounded-rate-jump-markov-process-on-a-compact-sp.md)
- [Borel measurability of the mass of each partition cell](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md)
- [Dominated convergence for the integrals in the polynomial generator](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Bounded pointwise limits of test functions and their generators in the martingale problem](../../../../Probability/markov-chains/martingale-problems/countable-bounded-pointwise-graph-core-for-marti.md)
- [Dynkin's π–λ theorem for extending the indicator tests from closed sets to Borel sets](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Simple function approximation for the positive and negative parts of bounded Borel tests](../../../../MeasureTheory/integration/approximation-by-simple-functions/exists-monotone-tendsto.md)
- [Inner regularity of finite measures on Polish spaces](../../../../MeasureTheory/measures/regular-measures/inner-regularity-of-finite-measures-on-polish-spaces/inner-regular-compact-closed-of-finite.md)
- [Portmanteau lower bound for the mass of an open set](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-lower-bound-on-open-sets.md)
- [Doob's maximal inequality for nonnegative submartingales on finite time grids](../../../../Probability/martingales/doob-s-lp-maximal-inequality/maximal-ineq.md)
- [Uniqueness in law for the K-allele martingale problem](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-k-allele-martingale-pr.md)

## Sources

- S. N. Ethier and T. G. Kurtz, "The infinitely-many-neutral-alleles diffusion model", *Advances in Applied Probability* 13(3):429–452, 1981, <https://doi.org/10.2307/1426779>
- S. N. Ethier and T. G. Kurtz, "Fleming–Viot processes in population genetics", *SIAM Journal on Control and Optimization* 31(2):345–386, 1993, <https://doi.org/10.1137/0331019>
- S. N. Ethier and R. C. Griffiths, "The transition function of a Fleming–Viot process", *Annals of Probability* 21(3):1571–1590, 1993, <https://doi.org/10.1214/aop/1176989131>
- R. C. Griffiths and D. Spanò, “Diffusion processes and coalescent trees”, in *Probability and Mathematical Genetics: Papers in Honour of Sir John Kingman*, Cambridge University Press, 2010, Chapter 15, [arXiv:1003.4650v1](https://arxiv.org/abs/1003.4650v1), §2, pp. 6–8: the mutation operator on a compact metric space, the rates after (2.11) and the finite-type generator (2.12) with mutation rate $\epsilon_j/2$ into type $j$ and $\theta=\sum_j\epsilon_j$.
- D. A. Dawson, *Introductory Lectures on Stochastic Population Systems*, lecture notes, 2017, [arXiv:1705.03781v1](https://arxiv.org/abs/1705.03781v1), §§7.5.1–7.5.2, pp. 99–100, Theorem 7.14 and (7.42)–(7.46) (the compact-space martingale problem and polynomial generator, with resampling parameter $\gamma=1$ here); §6.4.1, pp. 74–75, Remark 6.6 and (6.13) (aggregation of measurable partitions on $[0,1]$, with the $\theta/2$ convention of §6.4.1 rather than the $\theta$ in (6.11)).
- O. Papaspiliopoulos, M. Ruggiero and D. Spanò, “Conjugacy properties of time-evolving Dirichlet and gamma random measures”, *Electronic Journal of Statistics* 10 (2016), 3452–3489, [arXiv:1607.02896v2](https://arxiv.org/abs/1607.02896v2), §1.4, p. 12, (7) and §2.1.2, p. 15, paragraph before (11): the measurable-partition projection with parameters $\theta\nu_0(E_i)$ in the case of an atomless $\nu_0$.
- The projection for an arbitrary finite Borel partition of a compact metric space $E$ and any probability measure $\nu_0$, including the extension to bounded Borel tests and continuity of the cell masses, is derived here.
