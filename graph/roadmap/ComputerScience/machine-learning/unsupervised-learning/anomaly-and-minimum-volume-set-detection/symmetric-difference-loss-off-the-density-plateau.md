# Symmetric-difference loss off the density plateau

**Lemma (Rigollet–Vert, Proposition 2.1, positive margin exponent).** Let $p$ be a probability density with respect to a positive $\sigma$-finite measure $Q$ on $\mathcal X$. Fix $\lambda>0$ and $\gamma>0$. Suppose there are $c_0,\varepsilon_0>0$ such that $Q(\{0<|p-\lambda|\le\varepsilon\})\le c_0\varepsilon^\gamma$ for every $0<\varepsilon\le\varepsilon_0$. For each finite $L_Q>0$ there is a constant $C>0$ such that, for any measurable $G_1,G_2\subseteq\mathcal X$ with $Q(G_1\triangle G_2)\le L_Q$,

$$
Q((G_1\triangle G_2)\cap\{p\ne\lambda\})
\le C\left(\int_{G_1\triangle G_2}|p-\lambda|\,dQ\right)^{\gamma/(1+\gamma)}.
$$

Here $\triangle$ is symmetric difference. The part on $\{p=\lambda\}$ is excluded because it contributes zero to the weighted integral, even when it has positive $Q$-measure.

## Sources

- P. Rigollet and R. Vert, *Optimal rates for plug-in estimators of density level sets*, Bernoulli 15(4) (2009), Definition 2.1 and Proposition 2.1, p. 1158. <https://doi.org/10.3150/09-BEJ184>
