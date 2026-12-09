# Erdős Problem 1179, as a statement to prove

The statement that for every real $\varepsilon$ with $0 < \varepsilon < 1$, the following two bounds
hold. Upper bound: there is a function $k : \mathbb{N} \to \mathbb{N}$ with $k(N) / \log_2 N \to 1$
as $N \to \infty$ such that, for every sequence $(G_i)_{i \in \mathbb{N}}$ of finite abelian groups
with $|G_i| \to \infty$, the probability that a uniformly random $k(|G_i|)$-element subset of $G_i$
is $\varepsilon$-balanced tends to $1$ as $i \to \infty$. Lower bound: for every finite abelian
group $G$, every $\varepsilon$-balanced subset $A \subseteq G$ satisfies $|G| \le 2^{|A|}$.

Write $g_\varepsilon(N)$ for the least size for which a uniformly random subset of a group of order
$N$ is $\varepsilon$-balanced with probability tending to $1$. erdosproblems.com/1179 states: "It is
trivial that $g_\epsilon(N)\geq \log_2N$ for all $0\lt \epsilon<1$." and "Erdős and Hall [ErHa76]
proved that, for all $0\lt \epsilon<1$,
$g_\epsilon(N)\leq \left(1+O_\epsilon\left(\frac{\log\log\log N}{\log\log N}\right)\right)\log_2N$."
The teorth/erdosproblems record of the problem gives its status as "proved".

## Sources

- T. F. Bloom, Erdős Problems, Problem #1179, https://www.erdosproblems.com/1179 (status PROVED); resolution: P. Erdős and R. R. Hall, Probabilistic methods in group theory. II, Houston J. Math. 2 (1976), 173-180, erdosproblems.com/1179: g_ε(N) ≤ (1 + O_ε(log log log N / log log N)) log₂ N for all 0 < ε < 1.
