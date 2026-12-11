# Comparison and exactness of the Lasserre, Sherali–Adams, and Lovász–Schrijver hierarchies

For every $0/1$ polytope relaxation $K \subseteq [0, 1]^n$ and every level $t \in \{0, 1, \dots, n\}$ (under Laurent's $Q_t(K)$ indexing), the level-$t$ Lasserre relaxation is contained in both level-$t$ Sherali–Adams and $t$ rounds of Lovász–Schrijver $N_+$, and recovers the exact $0/1$ integer hull at level $n$.

Let $n \ge 1$ and let $K \subseteq [0, 1]^n$ be defined by linear inequalities $g_\ell(x) = b_\ell - a_\ell^\top x \ge 0$ ($\ell = 1, \dots, m$, including $0 \le x_i \le 1$), with $0/1$ integer hull $K_I = \operatorname{conv}(K \cap \{0, 1\}^n)$. Then for every $t \in \{0, 1, \dots, n\}$:

1. (**Validity and monotonicity**) The relaxations form a descending valid chain:

$$
K_I \subseteq \mathrm{Las}_n(K) \subseteq \cdots \subseteq \mathrm{Las}_t(K) \subseteq \cdots \subseteq \mathrm{Las}_0(K) \subseteq K.
$$

2. (**Domination of Sherali–Adams**) $\mathrm{Las}_t(K) \subseteq \mathrm{SA}_t(K)$ for every $t \in \{0, 1, \dots, n\}$.

3. (**Domination of Lovász–Schrijver $N_+$**) $\mathrm{Las}_t(K) \subseteq N_+^t(K)$ for every $t \in \{0, 1, \dots, n\}$ (and $\mathrm{Las}_t(K) \subseteq N_+(\mathrm{Las}_{t-1}(K))$ for $t \ge 1$).

4. (**Finite exactness at level $n$**) $\mathrm{Las}_n(K) = K_I$.

## Proof idea

Validity holds because any $x \in K \cap \{0, 1\}^n$ generates the rank-one moment vector $y_I = \prod_{i \in I} x_i$, for which $M_{t+1}(y) = z z^\top \succeq 0$ and $M_t(g_\ell * y) = g_\ell(x) w w^\top \succeq 0$. For (2) (Laurent 2003, Proposition 10), every Boolean junta $p_{J, H}(x) = \prod_{i \in J} x_i \prod_{j \in H} (1 - x_j)$ with $|J \cup H| \le t$ has degree at most $t$ and satisfies $p_{J, H}(x)^2 = p_{J, H}(x)$ modulo $\langle x_i^2 - x_i \rangle$; evaluating its quadratic form against $M_t(g_\ell * y) \succeq 0$ gives the linearized Sherali–Adams inequality $\langle g_\ell p_{J, H}, y \rangle \ge 0$, and $M_{t+1}(y) \succeq 0$ implies the junta nonnegativity constraints up to size $t + 1$. For (3) (Laurent 2003, Theorem 14 and Corollary 15), induct on $t \ge 1$: conditioning $y$ on $x_i = 1$ ($y_I \mapsto y_{I \cup \{i\}}$) and on $x_i = 0$ ($y_I \mapsto y_I - y_{I \cup \{i\}}$) preserves PSD moment and localizing matrices at level $t - 1$ because $x_i = x_i^2$ and $1 - x_i = (1 - x_i)^2$, showing $\mathrm{Las}_t(K) \subseteq N_+(\mathrm{Las}_{t-1}(K))$ and hence $\mathrm{Las}_t(K) \subseteq N_+^t(K)$. Part (4) follows immediately from $\mathrm{Las}_n(K) \subseteq \mathrm{SA}_n(K) = K_I$ (and also from $\mathrm{Las}_n(K) \subseteq N_+^n(K) = K_I$).

## Depends on

- [Lasserre moment semidefinite relaxation hierarchy](lasserre-moment-sdp-hierarchy.md)
- [Sherali–Adams polyhedral lift-and-project hierarchy](sherali-adams-polyhedral-hierarchy.md)
- [Lovász–Schrijver matrix lift-and-project operators](lovasz-schrijver-matrix-lift-operators.md)

## Proof depends on

- [Monotonicity and exactness of the Sherali–Adams hierarchy](sherali-adams-hierarchy-exactness.md)
- [Exactness and theta-body containment of the Lovász–Schrijver hierarchy](lovasz-schrijver-hierarchy-properties.md)
- [Lasserre moment semidefinite relaxation hierarchy](lasserre-moment-sdp-hierarchy.md)

## Sources

- M. Laurent, "A comparison of the Sherali–Adams, Lovász–Schrijver, and Lasserre relaxations for 0-1 programming", *Mathematics of Operations Research* 28(3) (2003), 470–496, §3.3, Proposition 10, Corollary 13, Theorem 14, and Corollary 15, <https://doi.org/10.1287/moor.28.3.470.16391>
- J. B. Lasserre, "An explicit equivalent positive semidefinite program for nonlinear 0-1 programs", *SIAM Journal on Optimization* 12(3) (2002), 756–769, <https://doi.org/10.1137/S1052623400380079>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 10, <https://doi.org/10.1007/978-3-319-11008-0>
