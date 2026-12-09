# Tests under a weak convergence assumption

Let $\Theta$ be a metric space with $\Theta = \Theta_0 \cup \Theta_1$, and let $S$ be a complete separable metric space. For each sample size $T$, the data $Y_T$ take values in $\mathbb R^{nT}$. A *model* $m$ is a sequence of families $\{F_T(m, \theta) : \theta \in \Theta\}$ of probability measures on the Borel sets of $\mathbb R^{nT}$, with $\theta \mapsto F_T(m, \theta)(A)$ measurable for every Borel $A$. Fix measurable maps $h_T : \mathbb R^{nT} \to S$, put $X_T = h_T(Y_T)$, and let $P_T(m, \theta)$ be the law of $X_T$ under $F_T(m, \theta)$. Let $\{P(\theta) : \theta \in \Theta\}$ be probability measures on the Borel sets of $S$ that are mutually equivalent, and put $\mu_P = P(\theta_0)$ for a fixed $\theta_0 \in \Theta$.

*Limiting problem.* A *test* in the limiting problem is a measurable $\varphi_S : S \to [0, 1]$. It has level $\alpha$ if $\sup_{\theta \in \Theta_0} \int \varphi_S\, dP(\theta) \le \alpha$, and for a probability measure $w$ on $\Theta_1$ its weighted average power is

$$
\mathrm{WAP}(\varphi_S) = \int \bigl(\int \varphi_S\, dP(\theta)\bigr) dw(\theta).
$$

Two optional constraints are

- (5) $\int \varphi_S\, dP(\theta) \ge \pi_0(\theta)$ for all $\theta \in \Theta_1$, for a given function $\pi_0$;
- (6) $\int (\varphi_S - \alpha) f_S\, dP(\theta) = 0$ for all $\theta \in \bar\Theta_0$ and $f_S \in \mathcal F_S$, for a given $\bar\Theta_0 \subseteq \Theta_0$ and a set $\mathcal F_S$ of bounded functions that are continuous $\mu_P$-almost everywhere.

*Sample problem.* The models of interest are those under which $X_T$ converges weakly to its limiting law,

$$
\mathcal M = \{ m : P_T(m, \theta) \to P(\theta) \text{ weakly for every } \theta \in \Theta \}.
$$

A test is a sequence of measurable $\varphi_T : \mathbb R^{nT} \to [0, 1]$. Its weighted average power in model $m$ is

$$
\mathrm{WAP}_T(\varphi_T, m) = \int \bigl(\int \varphi_T\, dF_T(m, \theta)\bigr) dw(\theta).
$$

The class $\mathcal C$ consists of the tests that satisfy, for every $m \in \mathcal M$,

- (8)

    $$
    \sup_{\theta \in \Theta_0} \limsup_{T \to \infty} \int \varphi_T\, dF_T(m, \theta) \le \alpha.
    $$

The asymptotic analogues of (5) and (6) are, for every $m \in \mathcal M$:

- (10) $\liminf_{T} \int \varphi_T\, dF_T(m, \theta) \ge \pi_0(\theta)$ for all $\theta \in \Theta_1$;
- (11)

    $$
    \lim_{T} \int (\varphi_T - \alpha)(f_S \circ h_T)\, dF_T(m, \theta) = 0
    $$

    for all $\theta \in \bar\Theta_0$ and $f_S \in \mathcal F_S$.

With $\pi_0 = 0$ and $\mathcal F_S = \{0\}$ these constraints do not bind; with $\pi_0 = \alpha$, (5) and (10) are unbiasedness; with $\mathcal F_S = \{1\}$, (6) and (11) are similarity on $\bar\Theta_0$.

## Depends on

None.

## Proof depends on

None: this page defines objects.

## Sources

- U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica* 79(2):395–435, 2011, <https://doi.org/10.3982/ECTA7793>: Section 2.1 (setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3), weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class $\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints (10)–(11)).
