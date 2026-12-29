# Stochastic exponents on the mono-directional path

**Model.** The traits are $0, 1, 2, \dots$ with wild type $0$. A trait-$i$ cell divides at rate $\alpha(i) > 0$ and dies at rate $\beta(i) \ge 0$; put $\lambda(i) = \alpha(i) - \beta(i)$ and assume $\lambda(0) > 0$. At each division the two daughters mutate independently, each from $i$ to $i + 1$ with probability $p_n(i) \in [0, 1]$, where

$$
n^{\ell(i)} p_n(i) \longrightarrow \mu(i) > 0 \qquad (n \to \infty)
$$

for every $i$, and some constant $c > 0$ satisfies $\ell(i) \ge c$ for every $i$. Fix an integer $N \ge 0$ and keep only the traits $0, \dots, N + 1$, so that cells of trait $N + 1$ do not mutate. Start from one wild-type cell, write $Z_i^{(n)}(t)$ for the number of trait-$i$ cells at time $t$, and let

$$
X_i^{(n)}(t) = \lambda(0)\,\frac{\log^+ Z_i^{(n)}\bigl(t \log n / \lambda(0)\bigr)}{\log n},
\qquad \log^+ x = \max(0, \log x), \quad \log^+ 0 = 0,
$$

be the [stochastic exponent](stoch-exponent.md) of $i$. Put

$$
\lambda_{\max}(i) = \max_{j \le i} \lambda(j), \qquad
\tilde t(i) = \sum_{j < i} \ell(j)\, \frac{\lambda(0)}{\lambda_{\max}(j)}.
$$

**Theorem.** Let $0 < T_1 < T_2$. The processes for all $n$ can be defined on one probability space, together with the birth–death process $Z_0$ with division rate $\alpha(0)$ and death rate $\beta(0)$ started from one cell and a random variable $W$, such that $e^{-\lambda(0) t} Z_0(t) \to W$ almost surely as $t \to \infty$ and, for every $\varepsilon > 0$, the probability that

$$
\bigl| X_i^{(n)}(t) - \mathbf 1_{\{W > 0\}}\, \lambda_{\max}(i)\, (t - \tilde t(i))_+ \bigr| \ge \varepsilon
$$

for some trait $i \le N$ and some $t \in [T_1, T_2]$ tends to $0$ as $n \to \infty$. Here $W$ has the [law](w-law.md) that is $0$ with probability $1 - q$ and, conditional on being positive, exponential with rate $q$, where $q = \lambda(0) / \alpha(0)$.

The source allows $\alpha(i) = 0$ and $\mu(i) = 0$. The conditions $\alpha(i) > 0$ and $\mu(i) > 0$ are added here.

## Sources

- V. Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Theorem 2.9 and Corollary 2.10, with $W$ from Definition 4.2 and equation (4.6).
