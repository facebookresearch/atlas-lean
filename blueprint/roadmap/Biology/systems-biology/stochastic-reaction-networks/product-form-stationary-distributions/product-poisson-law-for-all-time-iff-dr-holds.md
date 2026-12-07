# Product-Poisson law for all time iff DR holds

This page asks when a stochastic mass-action reaction network that starts from a product of Poisson distributions keeps a product-Poisson law at every later time. It also asks how this relates to a balance condition along the deterministic mass-action trajectory.

**Setting.** Consider a reaction network with species $S_1, \dots, S_d$, where $d$ is the number of species. Its complexes are vectors $y \in \mathbb{Z}_{\ge 0}^d$, that is, vectors of $d$ nonnegative integers that give the multiplicity of each species. Its reactions are $y_k \to y_k'$, indexed by $k$, with source complex $y_k$, product complex $y_k'$ and rate constants $\kappa_k > 0$. The stochastic model $X_t \in \mathbb{Z}_{\ge 0}^d$ is the continuous-time Markov chain whose $i$-th coordinate is the count of species $S_i$ at time $t \ge 0$, and $X_0$ is its initial state. Reaction $k$ changes the state by $y_k' - y_k$ and uses the mass-action intensity $\lambda_k(x) = \kappa_k \frac{x!}{(x - y_k)!}$. Here $\frac{x!}{(x-y)!} = \prod_{i=1}^d \frac{x_i!}{(x_i - y_i)!}$ when $x_i \ge y_i$ for all $i$, and it is $0$ otherwise. The deterministic model is $\dot c = \sum_k \kappa_k c^{y_k}(y_k' - y_k)$, where $c(t) \in \mathbb{R}^d_{\ge 0}$, $\dot c$ is its time derivative, and $c^{y} = \prod_i c_i^{y_i}$ with $0^0 = 1$.

**Notation.** $\prod_{i=1}^d$ and $\prod_i$ denote the product over $i = 1, \dots, d$. For vectors $x$, $c$ and $\tilde c$, the numbers $x_i$, $c_i$ and $\tilde c_i$ are their $i$-th coordinates, and $c_i(t)$ is the $i$-th coordinate of $c(t)$. The set $\mathbb{R}^d_{>0}$ contains the vectors of $d$ positive real numbers. $x_i!$ is the factorial of $x_i$, $e$ is Euler's number, $P$ denotes probability, $\mu(x) = P(X_0 = x)$ is the law of $X_0$, and $\|z\|_1 = \sum_i |z_i|$.

**Definition (DR condition).** A deterministic solution $c(t)$ satisfies the *dynamical and restricted complex balance* condition if for every complex $z$ with $\|z\|_1 \ge 2$ and every $t \ge 0$,

$$\sum_{k : y_k = z}\kappa_k c(t)^{z} = \sum_{k : y_k' = z}\kappa_k c(t)^{y_k}.$$

(Only complexes of molecularity at least two must balance, and only along the trajectory.)

**Theorem.** Suppose $X_0$ has the product-Poisson law $\mu(x) = \prod_{i=1}^d e^{-\tilde c_i}\tilde c_i^{x_i}/x_i!$ with $\tilde c \in \mathbb{R}^d_{>0}$. The following are equivalent:
1. the solution of the deterministic mass-action system with $c(0) = \tilde c$ satisfies the DR condition;
2. the law of $X_t$ is a product of Poissons, $P(X_t = x) = \prod_i e^{-c_i(t)}c_i(t)^{x_i}/x_i!$ for all $t \ge 0$, for some deterministic $c(t)$ with $c(0) = \tilde c$;
3. the same holds with $c(t)$ the solution of the deterministic mass-action system started at $\tilde c$.

## Sources

- David F. Anderson, David Schnoerr and Chaojie Yuan, "Time-dependent product-form Poisson distributions for reaction networks with higher order complexes", *Journal of Mathematical Biology* 80 (2020), 1919–1951, <https://doi.org/10.1007/s00285-020-01485-y>. Preprint version: arXiv:1904.11583 (2019), Theorem 3.1, <https://doi.org/10.48550/arXiv.1904.11583>.
