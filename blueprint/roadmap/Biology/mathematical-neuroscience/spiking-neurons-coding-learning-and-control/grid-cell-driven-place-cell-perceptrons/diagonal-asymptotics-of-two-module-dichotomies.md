# Diagonal asymptotics of two-module dichotomies

This page asks how fast the number of linearly separable dichotomies of a two-module grid code grows when both modules have the same period. It also compares that number with the number of all dichotomies.

**Setting.** Let two grid modules have the same integer period $\lambda$. A grid-like pattern is a vector $c\in\{0,1\}^{\lambda}\times\{0,1\}^{\lambda}$ with exactly one active cell in each module. The set of all such patterns is $C_{(\lambda,\lambda)}$. It has $\lambda^2$ elements, so it has $2^{\lambda^2}$ dichotomies (sets of active patterns). A place cell is a perceptron $(w,\theta)$ that is active on $c$ iff $w^{\mathsf T}c>\theta$. A dichotomy is realizable iff it is linearly separable. $N_{\lambda,\lambda}$ is the number of linearly separable dichotomies of $C_{(\lambda,\lambda)}$, and $\log$ is the natural logarithm.

**Theorem.** On the diagonal $N_{\lambda,\lambda}$ grows like a constant multiple of $(2\lambda)!/(2\log 2)^{2\lambda}$, a vanishing fraction of all $2^{\lambda^2}$ dichotomies.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix, Equation (62) (credited there to de Andrade, Lundberg and Nagle, 2015), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
