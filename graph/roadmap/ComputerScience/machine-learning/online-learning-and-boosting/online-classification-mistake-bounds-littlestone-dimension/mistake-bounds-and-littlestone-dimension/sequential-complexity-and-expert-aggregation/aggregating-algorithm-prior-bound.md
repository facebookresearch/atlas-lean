# The aggregating algorithm's loss bound with a nonuniform prior

Let $E$ be a finite nonempty set of experts and let $\pi$ be a probability vector on $E$ with $\pi_i>0$ for every $i$. Let $\eta>0$ and let $\lambda:\Gamma\times\Omega\to\mathbb R$ be an $\eta$-mixable loss for these experts, with prediction space $\Gamma$ and outcome space $\Omega$.

Initialize $p_{i,1}=\pi_i$. On round $t$, given predictions $\gamma_{i,t}\in\Gamma$, the aggregating algorithm chooses a prediction $\gamma_t\in\Gamma$ satisfying

$$
\lambda(\gamma_t,\omega)\le -\frac{1}{\eta}\ln\left(\sum_{i\in E}p_{i,t}e^{-\eta\lambda(\gamma_{i,t},\omega)}\right)
\qquad\text{for every }\omega\in\Omega.
$$

Mixability means that such a choice exists for every probability vector and every collection of predictions. After observing $\omega_t\in\Omega$, set $\ell_{i,t}=\lambda(\gamma_{i,t},\omega_t)$ and update

$$
p_{i,t+1}=\frac{p_{i,t}e^{-\eta\ell_{i,t}}}{\sum_{j\in E}p_{j,t}e^{-\eta\ell_{j,t}}}.
$$

For every integer $T\ge 1$, every sequence of expert predictions and outcomes, and each $i\in E$,

$$
\sum_{t=1}^T\lambda(\gamma_t,\omega_t)\le \sum_{t=1}^T\ell_{i,t}+\frac{1}{\eta}\ln\frac{1}{\pi_i}.
$$

## Depends on

- [Mixability and the aggregating rule](aggregating-algorithm-for-mixable-losses.md)
- [The relative interior of the simplex](../../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/pos-simplex.md)
- [Hedge weight update](../../../prediction-with-expert-advice/hedge-algorithm/update.md)
- [Total loss of an expert](../../../prediction-with-expert-advice/hedge-algorithm/expert-loss.md)

## Proof depends on

- [The Bregman divergence of the entropy is the Kullback–Leibler divergence](../../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-entropy-eq.md)

## Sources

- M. D. Reid, R. M. Frongillo, R. C. Williamson and N. Mehta, [*Generalized Mixability via Entropic Duality*](https://proceedings.mlr.press/v40/Reid15.html), COLT 2015, PMLR 40, Definition 1 (PDF p. 2), Example 1 and (2) (PDF pp. 4–5), Lemma 5 and the specialization following Lemma 8 (PDF pp. 6–7), Theorem 9, (9) and Appendix A.1 (PDF pp. 8, 17–18). The penalty here is their divergence from a point mass to the initial distribution for negative Shannon entropy scaled by $1/\eta$.
- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, §2, Assumption 1, (1) and footnote 1 (PDF p. 4), §3, (8)–(10), Proposition 1 and Appendix A (PDF pp. 6, 18), for the exp-concave case with weighted-mean predictions.
