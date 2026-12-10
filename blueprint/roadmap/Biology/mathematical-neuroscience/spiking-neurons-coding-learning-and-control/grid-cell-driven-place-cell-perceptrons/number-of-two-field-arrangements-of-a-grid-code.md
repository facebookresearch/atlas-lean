# Number of two-field arrangements of a grid code

This page counts the place-field arrangements with exactly two fields that a single perceptron can realize. The grid code it reads out may have any number of modules.

**Setting.** Let $M$ grid modules have integer periods $\lambda=(\lambda_1,\dots,\lambda_M)$. A grid-like pattern is a vector $c\in\{0,1\}^{\lambda_1}\times\dots\times\{0,1\}^{\lambda_M}$ with exactly one active cell in each module. The set of all such patterns is $C_\lambda$. A place cell is a perceptron $(w,\theta)$ that is active on $c$ iff $w^{\mathsf T}c>\theta$. A set of active patterns (a place-field arrangement, or dichotomy of $C_\lambda$) is realizable iff it is linearly separable. A two-field arrangement is a realizable arrangement with exactly two active patterns.

**Theorem.** For any $M$, the number of two-field arrangements is $\tfrac12\sum_{m=1}^M\lambda_m(\lambda_m-1)\prod_{n\ne m}\lambda_n$.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix, Equation (36), from Proposition 6, <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
