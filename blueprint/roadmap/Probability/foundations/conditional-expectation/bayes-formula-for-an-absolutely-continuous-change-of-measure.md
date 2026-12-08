# Bayes formula for an absolutely continuous change of measure

Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$ be a filtered probability space whose filtration satisfies the usual conditions of right continuity and completeness with respect to the $P$-null sets, let $Q$ be a probability measure on $\mathcal{F}_\infty = \sigma(\bigcup_t \mathcal{F}_t)$ that is absolutely continuous with respect to $P$, and let $L_\infty = dQ/dP$ on $\mathcal{F}_\infty$ and $L_t = E[L_\infty \mid \mathcal{F}_t]$ be its *density process*. Let $(\mathcal{Q}_t)$ be the augmentation of $(\mathcal{F}_t)$ by the $Q$-null sets.

**Theorem.** For every $\mathcal{F}_\infty$-measurable, $Q$-integrable random variable $H$ and every $t \ge 0$,

$$
E[L_\infty H \mid \mathcal{F}_t] = L_t \, E_Q[H \mid \mathcal{Q}_t] \quad P\text{-almost surely},
$$

where the right side is evaluated with an $\mathcal{F}_t$-measurable version of $E_Q[H \mid \mathcal{Q}_t]$.

*Proof.* Let $\Phi = E_Q[H \mid \mathcal{F}_t]$ and $C = L_t \Phi$. Since $\mathcal{Q}_t$ and $\mathcal{F}_t$ differ by $Q$-null sets, $\Phi$ is a version of $E_Q[H \mid \mathcal{Q}_t]$. $C$ is $\mathcal{F}_t$-measurable and integrable, as $E[L_t |\Phi|] = E[L_\infty |\Phi|] = E_Q[|\Phi|] \le E_Q[|H|]$. For $A \in \mathcal{F}_t$, the definition of $L_t$, the tower property and the definition of $Q$ give

$$
E[\mathbf{1}_A C] = E\big[ \mathbf{1}_A E[L_\infty \mid \mathcal{F}_t] \, E_Q[H \mid \mathcal{F}_t] \big] = E\big[ \mathbf{1}_A L_\infty E_Q[H \mid \mathcal{F}_t] \big] = E_Q\big[ \mathbf{1}_A E_Q[H \mid \mathcal{F}_t] \big] = E_Q[\mathbf{1}_A H] = E[\mathbf{1}_A L_\infty H] ,
$$

so $C = E[L_\infty H \mid \mathcal{F}_t]$. The second equality conditions $L_\infty$ on $\mathcal{F}_t$, the factor $\mathbf{1}_A \Phi$ being $\mathcal{F}_t$-measurable and $L_\infty \Phi$ integrable; the third and the last use $E_Q[W] = E[L_\infty W]$ for $Q$-integrable $W$; the fourth is the tower property under $Q$. $\square$

## Depends on

- [Conditional expectation given a σ-field](conditional-expectation-given-a-sigma-field/conditional-expectation.md): conditional expectations under $P$ and $Q$.

## Proof depends on

- [Tower property of conditional expectation](tower-property/tower-property.md): the second and fourth equalities.

## Sources

- P. Collin-Dufresne, R. Goldstein and J. Hugonnier, “A general formula for valuing defaultable securities”, *Econometrica* 72(5) (2004), 1377–1407, <https://doi.org/10.1111/j.1468-0262.2004.00538.x>; published version hosted by the third author's laboratory: <https://www.epfl.ch/labs/sfi-jh/wp-content/uploads/2019/07/formula.pdf>: Appendix A, Lemma A.3, with its proof.
