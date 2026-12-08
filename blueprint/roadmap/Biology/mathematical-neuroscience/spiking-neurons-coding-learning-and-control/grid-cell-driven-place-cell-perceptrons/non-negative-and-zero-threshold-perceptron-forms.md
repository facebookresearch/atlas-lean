# Non-negative and zero-threshold perceptron forms

This page asks how far a place-cell perceptron that reads out a modular grid code can be simplified. It asks whether its weights can be taken non-negative, or its threshold zero, without losing any realizable place-field arrangement.

**Setting.** Let $M$ grid modules have integer periods $\lambda=(\lambda_1,\dots,\lambda_M)$ and let $N=\sum_m\lambda_m$. A grid-like pattern is a vector $c\in\{0,1\}^{\lambda_1}\times\dots\times\{0,1\}^{\lambda_M}$ with exactly one active cell in each module. The set of all such patterns is $C_\lambda$. A place cell is a perceptron $(w,\theta)$, with weights $w\in\mathbb R^N$ and threshold $\theta\in\mathbb R$, that is active on $c$ iff $w^{\mathsf T}c>\theta$. A set of active patterns (a place-field arrangement, or dichotomy of $C_\lambda$) is realizable iff it is linearly separable. $\mathbf 1$ is the all-ones vector in $\mathbb R^N$.

**Proposition.** Because $\mathbf 1^{\mathsf T}c=M$ for every $c\in C_\lambda$, every realizable dichotomy is realized by a perceptron with non-negative weights, and also by one with zero threshold.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix, Proposition 2, <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
