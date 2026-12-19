# Abo Khamis-Ngo-Rudra: functional aggregate queries and the InsideOut algorithm

Functional aggregate queries express joins, constraint satisfaction, matrix products and inference as sum-product expressions. For a single semiring, InsideOut eliminates variables one at a time, pruning each step with indicator projections of the other factors, in time governed by the fractional FAQ-width of the elimination ordering.

**Theorem (Abo Khamis, Ngo and Rudra, 2016).** Let $(\mathbf D, \oplus, \otimes, 0, 1)$ be a commutative semiring whose operations take unit time. Variables $X_1, \dots, X_n$ range over finite domains $\mathrm{Dom}(X_i)$ with $|\mathrm{Dom}(X_i)| \ge 2$; the domains are fixed and known in advance. $\mathcal{H} = (\mathcal V, \mathcal E)$ is a multi-hypergraph on $\mathcal V = [n]$ with $m = |\mathcal E|$ hyperedges, and every variable lies in at least one hyperedge. For each $S \in \mathcal E$, a factor $\psi_S : \prod_{i \in S} \mathrm{Dom}(X_i) \to \mathbf D$ is given in listing form, as the list of pairs $(\mathbf x_S, \psi_S(\mathbf x_S))$ with $\psi_S(\mathbf x_S) \ne 0$; unlisted entries are $0$. Write $\|\psi_S\|$ for the number of listed entries and $N = \max_S \|\psi_S\|$. A single-semiring query (FAQ-SS) with free variables $X_1, \dots, X_f$ is

$$
\varphi(\mathbf x_{[f]}) = \bigoplus_{x_{f+1}} \cdots \bigoplus_{x_n} \ \bigotimes_{S \in \mathcal E} \psi_S(\mathbf x_S),
$$

and the output is the listing of its nonzero values, of size $\|\varphi\|$. For $T$ with $S \cap T \ne \emptyset$, the *indicator projection* $\psi_{S/T}$ on $\prod_{i \in S \cap T} \mathrm{Dom}(X_i)$ is $1$ at $\mathbf x_{S \cap T}$ if $\psi_S(\mathbf x_{S \cap T}, \mathbf x_{S - T}) \ne 0$ for some $\mathbf x_{S - T}$, and $0$ otherwise.

InsideOut eliminates $X_n, X_{n-1}, \dots, X_1$ in this order, starting from $\mathcal E_n = \mathcal E$. At step $k$ it sets $\partial(k) = \{S \in \mathcal E_k : k \in S\}$ and $U_k = \bigcup_{S \in \partial(k)} S$. For a bound variable ($k > f$) it computes

$$
\psi_{U_k - \{k\}}(\mathbf x_{U_k - \{k\}}) = \bigoplus_{x_k} \Big( \bigotimes_{S \in \partial(k)} \psi_S(\mathbf x_S) \Big) \otimes \Big( \bigotimes_{S \in \mathcal E_k - \partial(k),\ S \cap U_k \ne \emptyset} \psi_{S/U_k}(\mathbf x_{S \cap U_k}) \Big)
$$

by a worst-case optimal multiway join over the listings (OutsideIn). For a free variable ($k \le f$) it computes the Boolean factor $\psi_{U_k} = \bigotimes_{S \in \mathcal E_k,\, S \cap U_k \ne \emptyset} \psi_{S/U_k}$, which it saves for the final step, and its marginal $\psi_{U_k - \{k\}}(\mathbf x_{U_k - \{k\}}) = \bigvee_{x_k} \psi_{U_k}(\mathbf x_{U_k})$ in the $0/1$-OR semiring, where $a \vee b$ is $0$ if $a = b = 0$ and $1$ otherwise (equations (11) and (12)). In both cases the step ends by installing the new factor $\psi_{U_k - \{k\}}$ in the working hypergraph, $\mathcal E_{k-1} = (\mathcal E_k - \partial(k)) \cup \{U_k - \{k\}\}$ (Algorithm 1, line 11), so the factors of $\partial(k)$ are removed and the next step sees the marginal. Let $\psi_S$, $S \in \mathcal E_f$, be the numeric factors as they stand after all bound variables have been eliminated; these are kept unchanged by the free-variable steps. Finally it reports $\varphi$ by OutsideIn on $\bigotimes_{S \in \mathcal E_f} \psi_S \otimes \bigotimes_{k \le f} \psi_{U_k}$ (equation (13)), whose value at every $\mathbf x_{[f]}$ equals $\varphi(\mathbf x_{[f]})$ because each saved $\psi_{U_k}$ is $1$ wherever all $\psi_S$ with $S \in \mathcal E_f$ are nonzero. The fractional FAQ-width of the ordering is

$$
\mathrm{faqw}(\sigma) = \max_{k \in [n]} \rho^*_{\mathcal H}(U_k),
$$

where $\rho^*_{\mathcal H}(U)$ is the fractional edge cover number of $U$ using the hyperedges of the original $\mathcal H$. For FAQ-SS, every ordering that lists the free variables first and then the bound variables in any order computes $\varphi$, so the same holds after renaming along any such $\sigma$. Let $Z_{\mathrm{supp}}$ be the set of bindings $\mathbf x_{[f]}$ in the join of the supports of the final numeric factors, that is, with $\psi_S(\mathbf x_S) \ne 0$ for every $S \in \mathcal E_f$; the final OutsideIn call enumerates exactly these candidates, reports those whose product is nonzero and omits the others, so $\|\varphi\| \le |Z_{\mathrm{supp}}|$. InsideOut along $\sigma$ runs in time

$$
O\big( n^2 m + n^3 m \log(2+N) \cdot N^{\mathrm{faqw}(\sigma)} + f^2 (f + m) \log(2+N) \cdot |Z_{\mathrm{supp}}| \big).
$$

If $\mathbf D$ has no nonzero zero divisors ($a \otimes b = 0$ implies $a = 0$ or $b = 0$), then every candidate in $Z_{\mathrm{supp}}$ has a nonzero value $\varphi(\mathbf x_{[f]}) = \bigotimes_{S \in \mathcal E_f} \psi_S(\mathbf x_S)$, a product of nonzero entries, so $|Z_{\mathrm{supp}}| = \|\varphi\|$ and the last term becomes $f^2 (f + m) \log(2+N) \cdot \|\varphi\|$, the output-sensitive bound of the source; this holds for instance for the Boolean semiring, $(\mathbb R_{\ge 0}, +, \times)$ and the tropical semirings. Without this hypothesis the candidates can vastly outnumber the nonzero outputs: in $\mathbb Z/6\mathbb Z$ with two free variables $a, b$, no bound variables and unary factors $R(a) = 2$ and $S(b) = 3$ on $N$ values each, every bag has fractional cover weight $1$, $|Z_{\mathrm{supp}}| = N^2$ while every product is $2 \cdot 3 = 0$, so $\|\varphi\| = 0$; this is a statement about this recovery procedure, not a lower bound for every algorithm.

If some factor has no listed entry ($N$ counts it as size $0$), then $\varphi \equiv 0$ and the output is empty.

## Expansion

Correctness: $\otimes$ distributes over $\oplus$, so the sum over $x_k$ can be pushed past the factors not containing $X_k$. Multiplying in the indicator projections of the other factors does not change any value that survives the final product: an entry they set to $0$ is annihilated later anyway. So the new factor is a semijoin-reduced version of the basic variable-elimination factor. The free-variable phase is the semijoin-reduction and recovery phase of Yannakakis's algorithm, carried out in the $0/1$-OR semiring.

Running time: the join at step $k$ is over the relations $R(\psi_{S/U_k})$ for all $S \in \mathcal E_k$ meeting $U_k$. Its output is at most the AGM bound $\mathrm{AGM}_{\mathcal H}(U_k) \le N^{\rho^*_{\mathcal H}(U_k)}$, with respect to the original edges, because every intermediate edge is covered by the original edges it came from. Worst-case optimal joins (OutsideIn) meet this bound up to $O(n m \log N)$ factors. Intermediate factors are themselves bounded by $N^{\mathrm{faqw}(\sigma)}$, since $\mathrm{faqw}(\sigma) \ge 1$. Writing $\log(2+N)$ for $\log N$ covers $N \in \{0, 1\}$, and the data-independent $O(n^2 m)$ term accounts for computing $\partial(k)$ and $U_k$. For example, in $\varphi = \bigoplus_{b} R(a,b) \otimes S(b,c) \otimes T(a,c)$ with $a$ and $c$ free, eliminating $b$ uses the indicator $T_{/\{a,b,c\}}(a, c) = \mathbf 1[T(a, c) \ne 0]$, not the numeric factor $T$, so over the nonnegative reals a tuple with $R = S = 1$ and $T = 2$ still has aggregate value $2$, the factor $T$ being multiplied in only once, in the final step. The step is then the triangle join, with $\rho^* = 3/2$ rather than the cover $2$ of $\{a, b, c\}$ by $R$ and $S$ alone. The hypothesis that every variable lies in a hyperedge is what lets the algorithm read only the factor listings. Otherwise one adds a unary all-ones factor of size $|\mathrm{Dom}(X_i)|$ for each uncovered variable, and that size then counts in $N$.

The general FAQ problem, with several aggregates including product aggregates, needs precedence-respecting orderings and the extra steps for product aggregates. It is not part of this statement.

Key unstated prerequisites needed before this node is ready for formalization:

- Commutative semirings, the listing representation with default value $0$, conditional factors and indicator projections.
- Worst-case optimal joins (OutsideIn / Leapfrog Triejoin) and the AGM bound with fractional edge covers.
- The elimination hypergraph sequence $\mathcal E_k$, $\partial(k)$, $U_k$, the correctness of the indicator-augmented elimination step, and the free-variable elimination in the $0/1$-OR semiring with the recovery identity (13).

## Depends on

- [Worst-case optimal join algorithms (Generic-Join, NPRR, Leapfrog Triejoin)](../../join-processing/worst-case-optimal-join-algorithms.md)
- [AGM output-size bound for join queries](../../join-processing/agm-output-size-bound-for-join-queries.md)

## Proof depends on

- [Worst-case optimal join algorithms (Generic-Join, NPRR, Leapfrog Triejoin)](../../join-processing/worst-case-optimal-join-algorithms.md)
- [AGM output-size bound for join queries](../../join-processing/agm-output-size-bound-for-join-queries.md)

## Sources

- M. Abo Khamis, H. Q. Ngo and A. Rudra, "FAQ: questions asked frequently", *Proceedings of the 35th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2016)*, 13–28, [doi:10.1145/2902251.2902280](https://doi.org/10.1145/2902251.2902280). Numbering follows the full version, [arXiv:1504.04044v7](https://arxiv.org/abs/1504.04044): §1.2 (the FAQ expression and $|\mathrm{Dom}(X_i)| \ge 2$), Definitions 4.1–4.2 (listing representation, indicator projection), §4.2 (AGM bound and $\rho^*$), Theorem 5.1 (OutsideIn), §5.2.1 equation (8) and §5.2.2 (indicator-augmented elimination and free variables), §5.2.3 with Definition 5.4 and equations (10)–(13) (free-variable elimination and output recovery), Definition 5.2, Algorithm 1 (lines 8–11 and 19), Theorem 5.5, Proposition 5.9 and Definition 5.10 (fractional FAQ-width).
