# Nearest-neighbor matching estimator of the average treatment effect

Each unit $i = 1, \dots, N$ has potential outcomes $Y_i(0), Y_i(1)$, a treatment indicator $W_i \in \{0, 1\}$, the observed outcome $Y_i = Y_i(W_i)$ and covariates $X_i \in \mathbb{R}^k$. The estimand is $\tau = E[Y(1) - Y(0)]$. The setting assumes:

1. $X$ has compact convex support $\mathbb{X} \subseteq \mathbb{R}^k$ and a density bounded and bounded away from zero on it;
2. for almost every $x \in \mathbb{X}$, $W$ is independent of $(Y(0), Y(1))$ given $X = x$ (unconfoundedness), and $\eta < \Pr(W = 1 \mid X = x) < 1 - \eta$ for some $\eta > 0$ (overlap);
3. $(Y_i, W_i, X_i)$, $i = 1, \dots, N$, are independent draws from the distribution of $(Y, W, X)$;
4. $E|Y(0)| < \infty$ and $E|Y(1)| < \infty$.

Let $\mu_w(x) = E[Y(w) \mid X = x]$ for $w \in \{0, 1\}$ and $\varepsilon_i = Y_i - \mu_{W_i}(X_i)$. Fix a number of matches $M$ and suppose the sample has at least $M$ treated and $M$ control units and that, for each $i$, the distances $\|X_l - X_i\|$ to the units $l$ with $W_l = 1 - W_i$ are distinct (the source notes that ties have probability zero with continuous covariates and ignores them). Let $j_m(i)$ be the index of the unit with treatment $1 - W_i$ that is the $m$-th closest to unit $i$ in Euclidean distance of covariates, $J_M(i) = \{j_1(i), \dots, j_M(i)\}$, and

$$
K_M(i) = \sum_{l=1}^N \mathbf{1}\{i \in J_M(l)\}
$$

the number of times unit $i$ is used as a match. Matching is with replacement: a unit may be a match for several units. The imputed potential outcomes are $\hat Y_i(W_i) = Y_i$ and $\hat Y_i(1 - W_i) = M^{-1} \sum_{j \in J_M(i)} Y_j$, and the *matching estimator* is

$$
\hat\tau_M = \frac{1}{N}\sum_{i=1}^N \bigl(\hat Y_i(1) - \hat Y_i(0)\bigr) = \frac{1}{N}\sum_{i=1}^N (2W_i - 1)\Bigl(1 + \frac{K_M(i)}{M}\Bigr) Y_i .
$$

Its error decomposes as

$$
\hat\tau_M - \tau = \bigl(\overline{\tau(X)} - \tau\bigr) + E_M + B_M,
$$

with $\overline{\tau(X)} = N^{-1}\sum_i \bigl(\mu_1(X_i) - \mu_0(X_i)\bigr)$, $E_M = N^{-1}\sum_i (2W_i - 1)\bigl(1 + K_M(i)/M\bigr)\varepsilon_i$, and the *conditional bias*

$$
\begin{aligned}
B_M = \frac{1}{N}\sum_{i=1}^N (2W_i - 1)\, \frac{1}{M}\sum_{m=1}^M \bigl(&\mu_{1 - W_i}(X_i) \\
&- \mu_{1 - W_i}(X_{j_m(i)})\bigr).
\end{aligned}
$$

Both displayed identities are algebraic. For the first,

$$
\hat Y_i(1) - \hat Y_i(0) = (2W_i - 1)\bigl(Y_i - M^{-1}\sum_{j \in J_M(i)} Y_j\bigr);
$$

since every $j \in J_M(i)$ has $2W_j - 1 = -(2W_i - 1)$, the double sum $-\sum_i (2W_i - 1) M^{-1} \sum_{j \in J_M(i)} Y_j$ equals

$$
M^{-1} \sum_j (2W_j - 1) Y_j \cdot \#\{i : j \in J_M(i)\} = \sum_j (2W_j - 1) (K_M(j)/M) Y_j.
$$

For the second, substitute $Y_l = \mu_{W_l}(X_l) + \varepsilon_l$ in $\hat Y_i(1) - \hat Y_i(0)$ and use $W_{j_m(i)} = 1 - W_i$: the $\varepsilon$ terms give $E_M$ by the same regrouping, and the $\mu$ terms give

$$
\begin{aligned}
(2W_i - 1)\bigl(\mu_{W_i}(X_i) - M^{-1}\sum_m \mu_{1 - W_i}(X_{j_m(i)})\bigr) &= \mu_1(X_i) - \mu_0(X_i) \\
&\quad + (2W_i - 1) M^{-1} \sum_m \bigl(\mu_{1 - W_i}(X_i) - \mu_{1 - W_i}(X_{j_m(i)})\bigr),
\end{aligned}
$$

because

$$
(2W_i - 1)(\mu_{W_i}(X_i) - \mu_{1 - W_i}(X_i)) = \mu_1(X_i) - \mu_0(X_i);
$$

averaging over $i$ and subtracting $\tau$ gives the decomposition.

Item 4 makes $\mu_0, \mu_1$ and $\varepsilon_i$ well defined; it is not among the source's Assumptions 1–3, and the source's Assumption 4, used for its asymptotic results in Section 3, imposes bounded conditional fourth moments, which implies it.

## Depends on

- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

None: this page defines objects; the two identities are verified on the page by regrouping finite sums.

## Sources

- A. Abadie and G. W. Imbens, "Large sample properties of matching estimators for average treatment effects", *Econometrica* 74(1):235–267, 2006, <https://doi.org/10.1111/j.1468-0262.2006.00655.x>: Section 2.1 with Assumptions 1, 2 and 3 and the definitions of $j_m(i)$, $J_M(i)$, $K_M(i)$; Section 2.2 with equation (3); Section 3 with equations (7)–(10).
