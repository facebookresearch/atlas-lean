# Polymer cluster expansion and Kotecký–Preiss convergence criterion

For an abstract polymer gas whose activities satisfy the Kotecký–Preiss exponential smallness condition, the logarithm of the finite-volume partition function converges absolutely and yields exponential correlation decay.

Let $\mathcal{P}$ be a finite or countable set of **polymers** equipped with a symmetric, reflexive incompatibility relation $\gamma \not\sim \gamma'$ (in Euclidean field theory, polymers are connected unions of unit lattice cubes carrying decoupled covariance bonds). Assign to each polymer $\gamma \in \mathcal{P}$ a complex **activity** $z(\gamma) \in \mathbb{C}$. For any finite subset $\Lambda \subseteq \mathcal{P}$, the **polymer partition function** is

$$
Z_\Lambda = 1 + \sum_{k \ge 1} \frac{1}{k!} \sum_{\substack{\gamma_1, \dots, \gamma_k \in \Lambda \\ \gamma_i \sim \gamma_j \; (i \ne j)}} \prod_{i=1}^k z(\gamma_i).
$$

**Theorem (Kotecký–Preiss 1986; Glimm–Jaffe–Spencer 1974).** Suppose there exist nonnegative functions $a, d : \mathcal{P} \to [0, \infty)$ such that for every polymer $\gamma_0 \in \mathcal{P}$,

$$
\sum_{\gamma \in \mathcal{P} :\, \gamma \not\sim \gamma_0} |z(\gamma)|\, e^{a(\gamma) + d(\gamma)} \le a(\gamma_0).
$$

Then for every finite $\Lambda \subseteq \mathcal{P}$, $Z_\Lambda \ne 0$ and the Ursell–Mayer cluster expansion of $\log Z_\Lambda$ converges absolutely:

$$
\log Z_\Lambda = \sum_{k \ge 1} \frac{1}{k!} \sum_{\gamma_1, \dots, \gamma_k \in \Lambda} \phi^T(\gamma_1, \dots, \gamma_k) \prod_{i=1}^k z(\gamma_i),
$$

where $\phi^T$ is the Ursell function (vanishing unless the incompatibility graph on $\{\gamma_1, \dots, \gamma_k\}$ is connected), and, for every $\gamma_0 \in \mathcal{P}$, the clusters pinned at $\gamma_0$ obey Ueltschi's bound

$$
1 + \sum_{k \ge 2} \frac{1}{(k-1)!} \sum_{\gamma_2, \dots, \gamma_k \in \Lambda} |\phi^T(\gamma_0, \gamma_2, \dots, \gamma_k)| \prod_{i=2}^k |z(\gamma_i)| \le e^{a(\gamma_0)}.
$$

In weak-coupling constructive QFT ($\lambda / m^2 \ll 1$), applying the Glimm–Jaffe–Spencer decoupling expansion to the finite-volume Euclidean measure reduces correlation functions to a polymer gas satisfying this bound, proving existence of the infinite-volume limit, exponential clustering, and a positive mass gap.

## Expansion

Derived here, not stated by the cited sources: applying Ueltschi's theorem to the activities $z e^{d}$ and multiplying by $|z(\gamma_0)| e^{d(\gamma_0)}$ gives

$$
\sum_{k \ge 1} \frac{1}{(k-1)!} \sum_{\gamma_2, \dots, \gamma_k \in \Lambda} |\phi^T(\gamma_0, \gamma_2, \dots, \gamma_k)|\, |z(\gamma_0)| \prod_{i=2}^k |z(\gamma_i)|\, e^{d(\gamma_0) + \sum_{i=2}^k d(\gamma_i)} \le |z(\gamma_0)| e^{a(\gamma_0) + d(\gamma_0)}.
$$

## Depends on

- [Euclidean Gaussian free field measure and Wick ordering](gaussian-free-field-and-wick-ordering.md)

## Proof depends on

- [Euclidean Gaussian free field measure and Wick ordering](gaussian-free-field-and-wick-ordering.md)

## Sources

- R. Kotecký and D. Preiss, "Cluster expansion for abstract polymer models", *Communications in Mathematical Physics* 103 (1986), 491–498. https://doi.org/10.1007/BF01211762, Theorem 1 (abstract polymer cluster expansion criterion bounding incompatible cluster sums by $a(\gamma_0)$).
- D. Ueltschi, "Cluster expansions and correlation functions", *Moscow Mathematical Journal* 4 (2004), 511–522. https://doi.org/10.17323/1609-4514-2004-4-2-511-522, Theorem 1 (the pinned cluster bound, his bound (4), stated above in this page's notation).
- J. Glimm, A. Jaffe and T. Spencer, "The Wightman axioms and particle structure in the $P(\phi)_2$ quantum field model", *Annals of Mathematics* 100 (1974), 585–632. https://doi.org/10.2307/1970959, §2 (Glimm–Jaffe–Spencer decoupling cluster expansion for weakly coupled $P(\phi)_2$).
- J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987. https://doi.org/10.1007/978-1-4612-4728-9, Chapter 18, §§18.1–18.5 (cluster expansion, infinite-volume limit, and exponential decay of correlations).
