# Product-Poisson mean solves the mass-action ODE

This page looks at a stochastic mass-action reaction network whose law is a product of Poisson distributions at every time. It asks how the time-dependent Poisson parameters relate to the deterministic mass-action model of the same network.

**Setting.** Consider a reaction network with species $S_1, \dots, S_d$, where $d$ is the number of species. Its complexes are vectors $y \in \mathbb{Z}_{\ge 0}^d$ of $d$ nonnegative integers. Its reactions are $y_k \to y_k'$, indexed by $k$, with source complex $y_k$, product complex $y_k'$ and rate constants $\kappa_k > 0$. The stochastic model $X_t \in \mathbb{Z}_{\ge 0}^d$ is the continuous-time Markov chain whose $i$-th coordinate is the count of species $S_i$ at time $t \ge 0$. Reaction $k$ changes the state by $y_k' - y_k$ and uses the mass-action intensity $\lambda_k(x) = \kappa_k \frac{x!}{(x - y_k)!}$. Here $\frac{x!}{(x-y)!} = \prod_{i=1}^d \frac{x_i!}{(x_i - y_i)!}$ when $x_i \ge y_i$ for all $i$, and it is $0$ otherwise. The deterministic model (the deterministic equation) is $\dot c = \sum_k \kappa_k c^{y_k}(y_k' - y_k)$, where $\dot c$ is the time derivative of $c(t)$ and $c^{y} = \prod_i c_i^{y_i}$.

**Notation.** $\prod_{i=1}^d$ and $\prod_i$ denote the product over $i = 1, \dots, d$. The numbers $x_i$ and $c_i(t)$ are the $i$-th coordinates of $x$ and $c(t)$, $x_i!$ is the factorial of $x_i$, $e$ is Euler's number, $P$ denotes probability and $\mathbb{E}$ denotes expectation. The law of $X_t$ is a product of Poissons with parameter $c(t)$ when $P(X_t = x) = \prod_{i=1}^d e^{-c_i(t)}c_i(t)^{x_i}/x_i!$ for all $x \in \mathbb{Z}_{\ge 0}^d$ and all $t \ge 0$.

**Proposition.** For the stochastic mass-action model $X_t$ and a deterministic function $c(t)$ of $t \ge 0$: if the law of $X_t$ is a product of Poissons with parameter $c(t)$, then necessarily $\mathbb{E}[X_t] = c(t)$ solves the deterministic equation.

## Sources

- David F. Anderson, David Schnoerr and Chaojie Yuan, "Time-dependent product-form Poisson distributions for reaction networks with higher order complexes", *Journal of Mathematical Biology* 80 (2020), 1919–1951, <https://doi.org/10.1007/s00285-020-01485-y>. Preprint version: arXiv:1904.11583 (2019), Proposition 3.1, <https://doi.org/10.48550/arXiv.1904.11583>.
