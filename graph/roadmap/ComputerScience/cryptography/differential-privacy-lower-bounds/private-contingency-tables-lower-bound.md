# Price of privately releasing contingency tables

Kasiviswanathan, Rudelson, Smith and Ullman showed that releasing all $k$-attribute marginal tables of a binary database with too little noise allows an efficient attacker to reconstruct most of a sensitive attribute, via a new bound on the least singular value of random matrices with correlated rows.

**Theorem (Kasiviswanathan–Rudelson–Smith–Ullman, 2010).** Throughout, $\log x$ denotes $\max\{1, \log_2 x\}$. A database is $D \in (\{0,1\}^d)^n$, with $n$ rows of $d \ge 2$ binary attributes, and for a set $T$ of $k$ attributes the $k$-attribute marginal table of $D$ lists, for each of the $2^k$ settings of the attributes in $T$, the number of rows with that setting.

(a) Least singular value. For every constant $r \ge 2$ there are constants $c_r, c_r', C_r > 0$ such that, if $m \le c_r d^r / \log^{2r-2} m$ and $A$ is a $d \times m$ matrix with independent uniformly random entries in $\{0,1\}$, then the $d^r \times m$ matrix $\tilde A$ whose rows are all entry-wise products of $r$ rows of $A$ satisfies $\Pr[\sigma_m(\tilde A) \le c_r' \sqrt{d^r} / \log^{r^2+r+1} m] \le 2 \exp(-C_r d/\log^{2r-2} m)$.

(b) Attribute non-privacy. Let $k$ be a constant with $2 \le k \le d$, let $n \ge 1$, and let $d$ be large enough (depending on $k$) that the prefix length $b$ defined below is at least $1$; in particular the workload of $k$-attribute marginal tables is nonempty. Let $\mathcal{A}$ be any algorithm that releases all $k$-attribute marginal tables and, for every database, perturbs every released entry by at most

$$
o\Big(\min\Big\{ \sqrt{n}\,/\log^{k^2 - k + 1} n,\ \sqrt{d^{k-1}}\,/\log^{k^2 + k - 3} n \Big\}\Big).
$$

Let $b = \min\{n, \lfloor c\, (d-1)^{k-1}/\log^{2k-4}((d-1)^{k-1}) \rfloor\}$ for a suitable constant $c = c(k) > 0$ (for $k = 2$, $b = \min\{n, \lfloor c\,(d-1) \rfloor\}$). Then there is a polynomial-time adversary such that for every secret column $s \in \{0,1\}^n$ there is a database $D(s)$ whose last column is $s$ and whose first $d-1$ columns are public, such that the adversary, given $\mathcal{A}(D(s))$ and the public columns, recovers all but an $o(b)$ number of the first $b$ entries of $s$, with probability $1 - \mathrm{negl}(d)$ over the choice of the public columns. In particular $\tilde\Omega(\min\{n, d^{k-1}\})$ entries are recovered.

## Expansion

Choose the public columns as independent uniform bits, setting them to zero beyond the first $b$ rows. Let $M$ be the $(d-1)^{k-1} \times b$ matrix whose rows are indexed by ordered $(k-1)$-tuples $(j_1, \dots, j_{k-1})$ of public attributes, repetitions allowed, with row entry $\prod_i D_{\rho, j_i}$ in column $\rho$. The corresponding entry of $M s|_b$ counts the rows in which every attribute of the set $J = \{j_1, \dots, j_{k-1}\}$ and the sensitive attribute equal $1$. This is a conjunction over $|J| + 1 \le k$ distinct attributes, which need not appear literally among the released entries when $J$ has repetitions. Since $k \le d$, choose a set $T$ of exactly $k$ attributes containing $J$ and the sensitive attribute, and obtain the count by summing the at most $2^{k-1}$ entries of the released table for $T$ in which the attributes of $J$ and the sensitive attribute equal $1$ (marginalization). The derived entry is therefore perturbed by at most $2^{k-1}\eta$ if every released entry is perturbed by at most $\eta$, a constant factor for fixed $k$. The adversary inverts $M$ through its singular value decomposition on the derived noisy vector and rounds each coordinate at $1/2$. The noise contributes at most $\lVert e \rVert / \sigma_b(M)$ in $\ell_2$, where $\lVert e \rVert \le 2^{k-1}\eta\sqrt{(d-1)^{k-1}}$.

For $k \ge 3$, apply part (a) with $r = k - 1 \ge 2$, $d - 1$ in place of $d$ and $m = b$. The chosen $b$ satisfies its column cutoff, so $\sigma_b(M) \ge c' \sqrt{(d-1)^{k-1}}/\log^{k^2 - k + 1} b$ except with probability $\mathrm{negl}(d)$. With this bound on $\lVert e \rVert$, the $\ell_2$ error is $o(\sqrt b)$ as soon as $\eta = o(\sqrt b/\log^{k^2-k+1} b)$. For $b = n$ this is the first term of the displayed bound. For $b = \lfloor c (d-1)^{k-1}/\log^{2k-4}((d-1)^{k-1}) \rfloor$ it is $\sqrt{d^{k-1}}$ divided by $\log^{k^2 - 1}$ of the relevant quantity, up to constants, which is implied by the displayed second term since $k^2 + k - 3 \ge k^2 - 1$. In either case only $o(b)$ coordinates are rounded wrongly.

For $k = 2$, $M$ is a $(d-1) \times b$ matrix with independent entries, and the classical least-singular-value bound for such rectangular matrices with $b \le c(d-1)$ gives $\sigma_b(M) = \Omega(\sqrt{d-1})$ with overwhelming probability. This is a separate bound and not the case $r = 1$ of part (a).

The source's printed proof of Theorem 2.7 uses a prefix with a single logarithmic factor and refers to its Proposition 2.4, whose column cutoff differs from that of Theorem 2.5. The smaller prefix above is the one part (a) justifies, and it already gives the $\tilde\Omega(\min\{n, d^{k-1}\})$ conclusion. Part (a) itself is proved by decoupling the correlated rows, norm estimates on nets, and small-ball (Lévy concentration) bounds for sums with correlated coefficients.

Key unstated prerequisites needed before this node is ready for formalization:

- Entry-wise (Hadamard) products of rows and the reduction from marginal tables to linear queries $M s$.
- Least singular values of random matrices (part (a) for $r \ge 2$, and the classical bound for independent entries), decoupling, and Lévy concentration functions.
- Reconstruction by pseudo-inversion and rounding, with the counting argument from an $\ell_2$ error bound to Hamming error.

## Depends on

- [Dinur–Nissim reconstruction attack](../differential-privacy/dinurnissim-reconstruction-attack.md)

## Proof depends on

- [Reconstruction from linearly many random $\pm 1$ queries](reconstruction-from-random-queries.md)

## Sources

- S. P. Kasiviswanathan, M. Rudelson, A. Smith and J. Ullman, "The price of privately releasing contingency tables and the spectra of random matrices with correlated rows", Proc. 42nd ACM STOC (2010), 775–784, [https://doi.org/10.1145/1806689.1806795](https://doi.org/10.1145/1806689.1806795) (Theorem 2.5 (least singular value, with column cutoff $\log^{2r-2} m$ and loss $\log^{r^2+r+1} m$) and Theorem 2.7 (noise threshold) of the full version, §§2.1–2.2; the abstract states the $\tilde\Omega(\min\{n, d^{k-1}\})$ form).
