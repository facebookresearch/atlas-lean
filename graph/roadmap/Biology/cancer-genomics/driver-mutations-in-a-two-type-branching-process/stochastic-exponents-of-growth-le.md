# Stochastic exponents under non-increasing growth rates

**Model.** Let $V$ be a finite set of traits with wild type $0$ and a directed mutation graph without self-loops, such that every trait is reachable from $0$. A trait-$v$ cell divides at rate $\alpha(v) \ge 0$ and dies at rate $\beta(v) \ge 0$; put $\lambda(v) = \alpha(v) - \beta(v)$. At each division the two daughters mutate independently: a daughter of a trait-$v$ cell mutates to $u$ with probability $p_n(v, u) \ge 0$ on an outgoing edge $(v, u)$ and keeps trait $v$ otherwise, and the probabilities of the outgoing edges sum to at most $1$. Every edge $(v, u)$ has a label $\ell(v, u) > 0$ and a weight $\mu(v, u) > 0$ with

$$
n^{\ell(v, u)} p_n(v, u) \longrightarrow \mu(v, u) \qquad (n \to \infty).
$$

Assume that $\lambda(0) > 0$, that $\alpha(v) > 0$ for every trait $v$ with an outgoing edge, and that $\lambda(v) \le \lambda(0)$ for every trait $v$. Start from one wild-type cell, write $Z_v^{(n)}(t)$ for the number of trait-$v$ cells at time $t$, and let

$$
X_v^{(n)}(t) = \lambda(0)\,\frac{\log^+ Z_v^{(n)}\bigl(t \log n / \lambda(0)\bigr)}{\log n},
\qquad \log^+ x = \max(0, \log x), \quad \log^+ 0 = 0,
$$

be the [stochastic exponent](stoch-exponent.md) of $v$. Let $t(v)$ be the [smallest length](min-length.md) $\ell(v_0, v_1) + \cdots + \ell(v_{k-1}, v_k)$ of a walk $0 = v_0, v_1, \dots, v_k = v$ in the mutation graph.

**Theorem.** Let $0 < T_1 < T_2$. The processes for all $n$ can be defined on one probability space, together with the birth–death process $Z_0$ with division rate $\alpha(0)$ and death rate $\beta(0)$ started from one cell and a random variable $W$, such that $e^{-\lambda(0) t} Z_0(t) \to W$ almost surely as $t \to \infty$ and, for every $\varepsilon > 0$, the probability that

$$
\bigl| X_v^{(n)}(t) - \mathbf 1_{\{W > 0\}}\, \lambda(0)\, (t - t(v))_+ \bigr| \ge \varepsilon
$$

for some trait $v$ and some $t \in [T_1, T_2]$ tends to $0$ as $n \to \infty$. Here $W$ has the [law](w-law.md) that is $0$ with probability $1 - q$ and, conditional on being positive, exponential with rate $q$, where $q = \lambda(0) / \alpha(0)$.

The source allows $\alpha(v) = 0$ and $\mu(v, u) = 0$. The condition on the traits with an outgoing edge and the condition $\mu(v, u) > 0$ are added here.

## Sources

- V. Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Theorem 2.9 and Corollary 2.12, with $W$ from Definition 4.2 and equation (4.6).
