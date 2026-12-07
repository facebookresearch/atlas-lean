# Level-rho credible set for multiple regression

This page defines a credible set of variables for a Bayesian multiple regression model. It answers how to report uncertainty about which variables to select when correlated variables cannot be told apart.

Let $y \in \mathbb{R}^n$ be a response vector and $X \in \mathbb{R}^{n \times p}$ a matrix of $p$ explanatory variables. The multiple regression model is $y = X b + e$ with $e \sim \mathcal{N}_n(0, \sigma^2 I_n)$. Here $b \in \mathbb{R}^p$ is the vector of regression coefficients, $\sigma^2 > 0$ is the residual variance, $\mathcal{N}_n$ is the $n$-variate normal law and $I_n$ is the $n \times n$ identity matrix. Variable $j$ has a nonzero regression coefficient when $b_j \ne 0$. A posterior probability is a probability under the posterior distribution of $b$, given the data and the modelling assumptions. The level $\rho$ is a probability in $[0, 1]$.

**Definition.** A **level-$\rho$ credible set** for the multiple regression model is a subset $S \subseteq \{1, \dots, p\}$
having posterior probability at least $\rho$ of containing at least one variable with nonzero regression coefficient.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Wang, A. Sarkar, P. Carbonetto, and M. Stephens, "A Simple New Approach to Variable Selection in Regression, with Application to Genetic Fine Mapping", Journal of the Royal Statistical Society Series B 82 (2020), 1273–1300, <https://doi.org/10.1111/rssb.12388> (PMC10201948). Section 2.2, Definition 1.
