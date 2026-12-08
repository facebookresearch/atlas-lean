# Two-module dichotomy count via Stirling numbers

This page counts the place-field arrangements that a single perceptron can realize when it reads out a grid code with two modules. These are the linearly separable dichotomies of the two-module grid-like patterns.

**Setting.** Let two grid modules have integer periods $\lambda_1,\lambda_2$. A grid-like pattern is a vector $c\in\{0,1\}^{\lambda_1}\times\{0,1\}^{\lambda_2}$ with exactly one active cell in each module. The set of all such patterns is $C_{(\lambda_1,\lambda_2)}$. A place cell is a perceptron $(w,\theta)$ that is active on $c$ iff $w^{\mathsf T}c>\theta$. A set of active patterns (a place-field arrangement, or dichotomy of $C_{(\lambda_1,\lambda_2)}$) is realizable iff it is linearly separable.

**Definitions.** $S(n,k)$ is the number of ways to partition a set of $n$ elements into $k$ non-empty blocks. The poly-Bernoulli numbers $B^{(k)}_n$ ($k\in\mathbb Z$, $n\ge0$) are defined by $\operatorname{Li}_k(1-e^{-x})/(1-e^{-x})=\sum_{n\ge0}B^{(k)}_n\,x^n/n!$. Here $\operatorname{Li}_k(z)=\sum_{j\ge1}z^j/j^k$ is the polylogarithm.

**Theorem.** For two modules the number of linearly separable dichotomies of $C_{(\lambda_1,\lambda_2)}$ is

$$N_{\lambda_1,\lambda_2}=\sum_{k=0}^{\min(\lambda_1,\lambda_2)}(k!)^2\,S(\lambda_1+1,k+1)\,S(\lambda_2+1,k+1),$$

where $S(n,k)$ are Stirling numbers of the second kind; this is a poly-Bernoulli number.

## Expansion

With non-negative weights and cells ordered by weight within each module, the inactive set of a perceptron is a down-closed lattice set, i.e. a 2-dimensional Young diagram in $\{1,\dots,\lambda_1\}\times\{1,\dots,\lambda_2\}$. Each realizable diagram accounts for a multinomial number of dichotomies obtained by permuting cells within modules. For $M=2$ every Young diagram is realizable, so summing over diagrams by their numbers of distinct row and column lengths gives the Stirling-number formula.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix, Proposition 8, Equation (47), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
