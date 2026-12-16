# Finite-time extinction of prey in a fear–Allee SIP model with sublinear predation

**Model.** Susceptible prey $S$, infectious prey $I$ and predators $P$ satisfy

$$\begin{aligned}
\dot S &= \frac{b_0 S}{1 + k_1 P}\Bigl(1 - \frac{S + I}{K}\Bigr)(S - L) - d_0 S^r P - \frac{e_0 S I}{1 + k_2 P},\\
\dot I &= \frac{e_0 S I}{1 + k_2 P} - d_1 I P - a_1 I,\\
\dot P &= d_2 S^r P + d_3 I P - a_2 P,
\end{aligned}$$

with positive parameters, fear factors $1/(1 + k_i P)$ on prey birth and transmission, an Allee threshold $L$ ($L > 0$ strong, $L < 0$ weak), and aggregation exponent $0 < r < 1$ in the predation term $d_0 S^r P$ (herd defence: only prey on the herd boundary are exposed).

**Theorem.** Solutions with nonnegative data stay nonnegative. For a weak Allee effect ($L \le 0$), if $d_0 \ge d_2$ and $d_1 \ge d_3$, every such solution is bounded: $S(t) \le \max\{S(0), K\}$ and, for $0 < \mu \le \min\{a_1, a_2\}$, $(S + I + P)(t) \le \max\{(S + I + P)(0),\, M/\mu\}$ with $M = \sup_{0 \le S \le \max\{S(0),K\}}\big[b_0 S (S - L)(1 - S/K)_+ + \mu S\big]$. For a strong Allee effect ($L > 0$) boundedness can **fail**, whatever the $d_i$: the invariant face $\{P = 0\}$ can carry solutions with $I(t) \to \infty$ exponentially (see the correction below).

**Finite-time extinction.** Suppose $0 < r < 1$ and on $[0, t_{ext})$

$$0 < S(t) < L, \qquad S(t) + I(t) \le K, \qquad P(t) \ge \underline P > 0 .$$

Then $S$ reaches $0$ in finite time, and

$$t_{ext} \le \frac{S(0)^{1-r}}{(1 - r)\, d_0\, \underline P}.$$

The bound decreases with stronger predator pressure ($\underline P$, $d_0$) and with stronger aggregation (smaller $r$ when $S(0) < 1$). Extinction of $S$ then triggers a cascade collapse of the infectious prey and the predators.

## Expansion

Under the hypotheses the logistic–Allee birth term is nonpositive (since $S < L$ and $S + I \le K$) and the infection loss $e_0SI/(1 + k_2P)$ is nonnegative, so $\dot S \le -d_0 \underline P\, S^r$. Comparison with $\dot u = -c u^r$, whose solution $u(t)^{1-r} = u(0)^{1-r} - (1 - r) c t$ hits zero at $t = u(0)^{1-r}/((1-r)c)$, gives the bound. The non-Lipschitz term $S^r$ at $S = 0$ is what permits extinction in finite time; with linear predation ($r = 1$) the decay is only exponential. Aggregation thus protects the herd at high density but accelerates collapse below the Allee threshold.

For boundedness with $L \le 0$, sum the equations: with $Q = S + I + P$, $\dot Q = T - a_1 I - a_2 P + (d_2 - d_0)S^rP + (d_3 - d_1)IP$, where $T = \frac{b_0S}{1 + k_1P}\big(1 - \frac{S+I}{K}\big)(S - L)$. Since $S - L \ge 0$, $T \le 0$ when $S + I \ge K$ and otherwise $T \le b_0S(S - L)(1 - S/K)$, so $T \le b_0 S(S - L)(1 - S/K)_+$; also $\dot S \le 0$ whenever $S \ge K$, which gives $S(t) \le \max\{S(0), K\}$. Hence $\dot Q + \mu Q \le M$ and the stated bound follows by comparison.

**Correction to the source's boundedness theorem.** Theorem 2.2 of the preprint states that, for positive initial data, "if $d_0 \ge d_2$ and $d_1 \ge d_3$, then the solution trajectory … remains uniformly bounded for all $t \ge 0$", for every Allee threshold $L$. Its proof bounds $b_0S\big(1 - \frac{N}{K}\big)(S - L)$, $N = S + I$, by $b_0N\big(1 - \frac{N}{K}\big)(N + |L|)$ using $S - L \le N + |L|$. That step is invalid when $1 - N/K < 0$, since multiplying by a negative factor reverses the inequality. In particular, when $0 < S < L$ and $N > K$ the left side equals $b_0S\big(\frac{N}{K} - 1\big)(L - S) > 0$ and grows linearly in $I$, while the right side tends to $-\infty$. Counterexample: Table 1 values ($b_0 = 3$, $e_0 = 4$, $K = 4$, $a_1 = 0.4$, $a_2 = 0.8$, $d_0 = d_1 = 0.7$, $d_2 = d_3 = 0.4$, $r = 0.5$, $k_1 = 0.1$, $k_2 = 0.85$) with $L = 10$ and $P(0) = 0$, so $P \equiv 0$ and both fear factors equal $1$. Then $\dot S/S = b_0(1 - S/K)(S - L) + I\big(b_0(L - S)/K - e_0\big)$ equals $0.5I > 0$ at $S = 4$ and $3.75 - 0.25I < 0$ at $S = 5$ for $I \ge 16$, and $\dot I/I = e_0S - a_1 \ge 15.6$ for $S \ge 4$. So $\{4 \le S \le 5,\ I \ge 16,\ P = 0\}$ is forward invariant and on it $I(t) \ge I(0)e^{15.6t}$. Numerically, the solution from $(S, I, P)(0) = (2.6, 10, 0)$ enters this region by $t = 0.2$, with $S \approx 4.68$ and $I \approx 296$. The failure does not need $L > K$: with $e_0 = 0.5$, $L = 3 < K$ and the other Table 1 values, the region $\{2 \le S \le 2.5,\ I \ge 6.01,\ P = 0\}$ is forward invariant (there $\dot S/S = 0.25I - 1.5 > 0$ at $S = 2$, $\dot S/S = -0.5625 - 0.125I < 0$ at $S = 2.5$) and $\dot I/I \ge 0.6$. By continuous dependence, positive initial data with $P(0)$ small follow these solutions to arbitrarily large values, so no data-independent bound holds for positive data either. The page therefore restricts boundedness to $L \le 0$. The finite-time extinction result does not use boundedness: it assumes $S + I \le K$ on $[0, t_{ext})$ directly.

## Sources

- K. Antwi-Fordjour, E. M. Takyi, "Aggregation as a Double-Edged Sword: Fear, Allee Effects, and Finite-Time Collapse", *Mathematical Biosciences and Engineering* 23(10) (2026), 2998–3036, model (Section 2), Table 1 (parameter values) and Theorem 2.1, <https://doi.org/10.3934/mbe.2026104>. The published article states Theorem 2.2 with the extra hypothesis $S(0)+I(0)\le K$ and has no Theorem 6.2.
- Its preprint, arXiv:2606.17586 (v1), Theorems 2.2 (with the proof step corrected above) and 6.2, <https://doi.org/10.48550/arXiv.2606.17586>.
