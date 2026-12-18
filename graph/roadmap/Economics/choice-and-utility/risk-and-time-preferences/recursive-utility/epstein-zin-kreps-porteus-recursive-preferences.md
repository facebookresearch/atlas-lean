# Epstein–Zin and Kreps–Porteus recursive preferences theorem

Temporally consistent families of continuous expected-utility preferences over temporal lotteries with compact Polish payoff spaces are exactly the recursive expected utility preferences, preference for early resolution of uncertainty corresponds to convex aggregators, and with a constant-elasticity aggregator and a Kreps–Porteus certainty equivalent an upper semicontinuous infinite-horizon recursive utility exists on the Epstein–Zin consumption space.

**Setting.** Let $T$, the compact Polish payoff spaces $Z_t$, the spaces $D_t$ of temporal lotteries with the topology of weak convergence, the point masses $\delta_{(z,d)}$, the expectations $E_p[\cdot]$, recursive expected utility representations with their intervals $I_{t+1}$, and the infinite-horizon sets $Y(b; l)$ and spaces $D(b)$ and $D(b; l)$, $1 \le b \le \infty$, with the identification of $d \in D(b)$ with a pair $(c, m)$, be as in the temporal lottery model. For $p, q \in D_t$ and $\alpha \in [0,1]$, $\alpha p + (1-\alpha) q$ is the mixture of the two measures. The axioms on a family of relations $\succsim_t$ on $D_t$, $t = 0, \dots, T$, are:

- **KP1** each $\succsim_t$ is complete and transitive;
- **KP2 (continuity)** for every $t$ and $q \in D_t$, the sets $\{p \in D_t : p \succsim_t q\}$ and $\{p \in D_t : q \succsim_t p\}$ are closed in the topology of weak convergence;
- **KP3 (substitution)** if $p \succ_t q$ and $\alpha \in (0,1)$, then $\alpha p + (1-\alpha) r \succ_t \alpha q + (1-\alpha) r$ for every $r \in D_t$;
- **KP4 (temporal consistency)** for $t \lt T$, $z \in Z_t$ and $d, d' \in D_{t+1}$: $\delta_{(z,d)} \succsim_t \delta_{(z,d')} \iff d \succsim_{t+1} d'$.

Each $\succsim_t$ depends on the period $t$ only and not on the payoffs received before $t$; this is the payoff-history independence of Kreps and Porteus.

For $t \lt T$, $\succsim_t$ *weakly prefers early resolution of uncertainty* if for all $z \in Z_t$, $d, d' \in D_{t+1}$ and $\alpha \in [0,1]$

$$\alpha\,\delta_{(z,d)} + (1-\alpha)\,\delta_{(z,d')} \succsim_t \delta_{(z,\ \alpha d + (1-\alpha) d')}.$$

For $0 \lt \beta \lt 1$ and nonzero real numbers $\rho, \alpha$ less than $1$, a function $V\colon D(b) \to [0, \infty)$, written $V(c, m)$ through the identification above, solves the *Epstein–Zin recursion* if for every $(c, m)$

$$V(c, m) = \Big[ c^{\rho} + \beta \Big( \int V^{\alpha}\,dm \Big)^{\rho/\alpha} \Big]^{1/\rho},$$

that is, $V(c, m) = W\big(c, \mu(V[m])\big)$ for the constant-elasticity aggregator $W(c, y) = (c^{\rho} + \beta y^{\rho})^{1/\rho}$ and the Kreps–Porteus certainty equivalent $\mu(P) = (\int x^{\alpha}\,dP(x))^{1/\alpha}$ of the distribution $V[m]$ of future utility under $m$ (with the extended-value conventions of Epstein and Zin when $\rho \lt 0$).

**Theorem (Kreps–Porteus 1978; Epstein–Zin 1989).**

1. A family $(\succsim_t)_{t=0}^{T}$ satisfies KP1–KP4 if and only if it has a recursive expected utility representation $(U_T, (u_t)_{t \lt T})$.
2. Given such a representation and $t \lt T$, $\succsim_t$ weakly prefers early resolution of uncertainty if and only if $u_t(z, \cdot)$ is convex on $I_{t+1}$ for every $z \in Z_t$.
3. Let $0 \lt \beta \lt 1$ and let $\rho, \alpha$ be nonzero real numbers less than $1$.
    - If $\rho \gt 0$, $1 \le b \lt \infty$ and $\beta b^{\rho} \lt 1$, the Epstein–Zin recursion has a solution $V$ on $D(b)$ that is upper semicontinuous on $D(b; l)$ for every $l \gt 0$.
    - If $\rho \lt 0$, the Epstein–Zin recursion has a solution $V$ on $D(\infty)$ that is upper semicontinuous on $D(b; l)$ for every $b \ge 1$ and $l \gt 0$.

    In both cases the solution is nontrivial: on a deterministic consumption program $(c_0, c_1, \dots)$ in $\bigcup_{l \gt 0} Y(b; l)$ it equals $\big(\sum_{t \ge 0} \beta^{t} c_t^{\rho}\big)^{1/\rho}$.

Part 3 asserts existence and upper semicontinuity, not uniqueness or continuity. Epstein and Zin state that their weighted contraction argument applies to the Kreps–Porteus certainty equivalent when $\alpha$ and $\rho$ have the same sign, giving uniqueness and stronger continuity, and they carry it out for $0 \lt \rho \le \alpha$ with $\beta b^{\rho} \lt 1$, where the solution is the unique fixed point in a weighted space of functions on $D(b)$ and is continuous on each $D(b; l)$. In the remaining cases, opposite signs of $\alpha$ and $\rho$ included, their solution is a monotone limit of iterates, which yields existence and upper semicontinuity only.

## Depends on

- [Temporal lotteries and the recursive utility model](temporal-lotteries-and-recursive-utility-model.md)
- [Rational preference relation](../../preference-relations-and-choice/preference.md)

## Proof depends on

- [Herstein–Milnor mixture-space theorem](../../von-neumann-morgenstern-expected-utility-theorem/herstein-milnor-mixture-space-theorem.md)
- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Expansion

- Part 1, necessity: by backward induction each $U_t$ is bounded and continuous on the compact space $Z_t \times D_{t+1}$, because $d \mapsto E_d[U_{t+1}]$ is continuous for weak convergence and $u_t$ is continuous; hence $p \mapsto E_p[U_t]$ is continuous and affine on $D_t$, which gives KP1–KP3, and strict monotonicity of $u_t(z, \cdot)$ gives KP4.
- Part 1, one period: on the mixture set $D_t$, KP1 and KP3 together with the mixture continuity implied by KP2 give the hypotheses of the mixture-space theorem, and continuity in the topology of weak convergence upgrades the affine representation to $p \mapsto E_p[U_t]$ for a bounded continuous $U_t$ on $Z_t \times D_{t+1}$, unique up to a positive affine transformation (Kreps–Porteus 1978, Lemma 3, p. 190).
- Part 1, linking periods: KP4 shows that $U_t(z, d)$ depends on $d$ only through $E_d[U_{t+1}]$, strictly increasingly, which defines $u_t$ on $\{(z, y) : y \in I_{t+1}\}$; normalizing each $U_t$ at a best and a worst element makes $u_t$ continuous, and it is then extended continuously to $Z_t \times \mathbb{R}$, strictly increasing in $y$ (Kreps–Porteus 1978, Lemma 4, p. 191, and Theorem 1, p. 192). Kreps and Porteus state these results for relations on dynamic choice problems that may depend on the payoff history; their Theorem 2 and Corollaries 1–2 (pp. 195–196) transfer them to temporal lotteries, and for relations that ignore past payoffs the affine representations for different histories are positive affine transforms of one another, so Axiom 6.1 holds and Corollary 4 (p. 199) gives $U_T$ and $u_t$ free of the payoff history.
- Part 2: for $a = E_d[U_{t+1}]$ and $a' = E_{d'}[U_{t+1}]$, the two sides of the early-resolution comparison have utilities $\alpha u_t(z, a) + (1-\alpha) u_t(z, a')$ and $u_t(z, \alpha a + (1-\alpha) a')$, and every pair of points of the interval $I_{t+1}$ arises this way (Kreps–Porteus 1978, Theorem 3, p. 197).
- Part 3, contraction case ($0 \lt \rho \le \alpha$, $\beta b^{\rho} \lt 1$): rewrite the recursion for $U = V^{\rho}/\rho$, verify monotonicity, $T(0)$ in the weighted space and the discounting condition $T(u + \lambda h) \le T(u) + \theta \lambda h$ with $\theta \lt 1$ for a suitable weight $h$ (using Minkowski's inequality), and apply the weighted contraction mapping theorem, a form of Banach's fixed point theorem on a weighted sup-norm space; the iterates of $0$ are continuous on each compact $D(b; l)$ and converge uniformly there, so the fixed point is continuous on $D(b; l)$ (Epstein–Zin 1989, Appendix 3, Case 1, pp. 963–964).
- Part 3, remaining cases: for $\rho \gt 0$, start from the solution $v^{\ast}$ of the contraction case with the risk-neutral certainty equivalent and iterate the recursion; since the Kreps–Porteus certainty equivalent with $\alpha \lt 1$ lies below the mean, the iterates decrease, their limit solves the recursion by the monotone convergence theorem and the continuity condition MV.1 on certainty equivalents, and it is upper semicontinuous as an infimum of continuous functions (Case 2). For $\rho \lt 0$, a decreasing sequence of nonpositive extended-real functions built from the recursion has a limit that solves it and is upper semicontinuous on each $D(b; l)$ (Case 3) (Epstein–Zin 1989, Appendix 2, Lemma A2.1, and Appendix 3, pp. 962–965).

## Sources

- David M. Kreps and Evan L. Porteus, *Temporal Resolution of Uncertainty and Dynamic Choice Theory*, *Econometrica* 46(1):185–200, 1978, [doi:10.2307/1913656](https://doi.org/10.2307/1913656), Section 1 (compact Polish payoff spaces and Lemma 1, p. 187), Section 2 (Axioms 2.1–2.3, continuity in the topology of weak convergence and Lemma 3, pp. 189–190), Section 3 (Axiom 3.1, p. 190; Lemma 4, p. 191; Theorem 1, p. 192), Section 4 (temporal lotteries, Axioms 4.1–4.3 and Theorem 2, pp. 193–195; Corollaries 1–2, pp. 195–196), Section 5 (Theorem 3, p. 197) and Section 6 (Axiom 6.1 and Corollary 4, p. 199).
- Larry G. Epstein and Stanley E. Zin, *Substitution, Risk Aversion, and the Temporal Behavior of Consumption and Asset Returns: A Theoretical Framework*, *Econometrica* 57(4):937–969, 1989, [doi:10.2307/1913778](https://doi.org/10.2307/1913778), Section 2 (the consumption space, Theorems 2.1–2.2, pp. 940–944), Section 3 (recursive utility (3.4), the aggregator (3.5) and condition MV.1, pp. 945–946; Theorem 3.1, p. 946; the Kreps–Porteus class (3.7)–(3.8), pp. 947–948), Appendix 2 (Lemma A2.1, p. 962) and Appendix 3 (proof of Theorem 3.1: the weighted contraction mapping theorem and the remark on same-sign parameters, p. 963; Cases 1–3, pp. 963–965).
