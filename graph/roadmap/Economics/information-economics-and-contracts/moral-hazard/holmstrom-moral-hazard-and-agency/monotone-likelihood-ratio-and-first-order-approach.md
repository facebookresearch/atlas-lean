# Monotone likelihood ratio, CDFC, and validity of the first-order approach

Under Rogerson's assumptions (A.1)–(A.10), the monotone likelihood ratio condition (MLRC), and the convexity of the distribution function condition (CDFC), every doubly-relaxed optimum solves the unrelaxed problem with nondecreasing wages; when a doubly-relaxed optimum exists below the upper effort endpoint, the doubly-relaxed, relaxed, and unrelaxed problems coincide at interior actions.

Consider a finite-outcome [Holmström moral-hazard problem](risk-averse-principal-agent-moral-hazard-model.md) with ordered outcomes $Y = \{y_1 < \dots < y_n\}$, compact action set $A = [\underline{a}, \bar{a}]$, cumulative probabilities $F_k(a) = \sum_{j=1}^k p_j(a)$, and the risk-neutral principal specialization of Rogerson's assumptions (A.1)–(A.10):

- (A.1)–(A.2): $p_j(a) > 0$ and $p_j$ is $C^2$ on $A$ for every $j \in \{1, \dots, n\}$;
- (A.3)–(A.5): the principal is risk neutral, maximizing expected monetary profit $\sum_{j=1}^n (y_j - w_j) p_j(a)$ (i.e., linear principal utility $G(x) = x$ on $\mathbb{R}$, satisfying $G' = 1 > 0$, $G'' = 0 \le 0$, and $\lim_{x \to -\infty} G(x) = -\infty$);
- (A.6)–(A.8): agent utility $u : (\underline{w}, \infty) \to \mathbb{R}$ is $C^2$, strictly increasing, strictly concave, with $\lim_{w \downarrow \underline{w}} u(w) = -\infty$, and effort cost is linear $c(a) = a$ (for any $C^2$ strictly increasing convex cost $c$ with $c' > 0$, reparametrize effort by $\tilde{a} = c(a)$ so that $F_k \circ c^{-1}$ satisfies CDFC below);
- (A.9)–(A.10): a solution to the doubly-relaxed program exists, and a solution to the unrelaxed program exists with $a > \underline{a}$.

Define two distributional conditions on $A$:

1. **MLRC:** the likelihood ratio $p_j'(a) / p_j(a)$ is nondecreasing in $j \in \{1, \dots, n\}$ for every $a \in A$.
2. **CDFC:** $F_k(a)$ is convex in $a$ ($F_k''(a) \ge 0$) for every $k \in \{1, \dots, n\}$ and $a \in A$.

**Theorem (Rogerson 1985, Proposition 1 and Corollaries 1–3).** Under (A.1)–(A.10), MLRC, and CDFC:

1. Every solution $(w^*, a^*)$ to the doubly-relaxed program solves the unrelaxed problem, has nondecreasing wages $w_1^* \le \dots \le w_n^*$, and makes the agent's objective $a \mapsto \sum_{j=1}^n u(w_j^*) p_j(a) - a$ concave on $A$; if $a^* < \bar{a}$, it also solves the relaxed program.
2. Assuming in addition that a solution to the doubly-relaxed program exists with $a < \bar{a}$, for every pair $(w^*, a^*)$ with interior action $a^* \in (\underline{a}, \bar{a})$, $(w^*, a^*)$ solves the doubly-relaxed program if and only if it solves the relaxed program if and only if it solves the unrelaxed problem.

## Depends on

- [Holmström risk-averse moral-hazard principal–agent problem](risk-averse-principal-agent-moral-hazard-model.md)

## Proof depends on

- [Holmström risk-averse moral-hazard principal–agent problem](risk-averse-principal-agent-moral-hazard-model.md)
- [First-order stochastic dominance raises expected utility](../../../choice-and-utility/first-order-stochastic-dominance/expected-utility-le-of-first-order-domin-2.md)

## Expansion

Decomposing Rogerson's first-order-approach theorem into self-contained steps requires:

- **Effort-cost reparametrization:** reducing any $C^2$ strictly increasing convex cost $c(a)$ ($c' > 0$) to Rogerson's linear disutility $u(w) - \tilde{a}$ via $\tilde{a} = c(a)$ (Rogerson footnote 5), verifying that MLRC is preserved and CDFC holds in $\tilde{a}$.
- **Doubly-relaxed KKT multipliers (Lemma 2) and MLRC monotonicity (Lemma 3):** applying KKT to the doubly-relaxed program to obtain nonnegative multipliers $\lambda, \mu \ge 0$ in $1 / u'(w_j^*) = \lambda + \mu p_j'(a^*) / p_j(a^*)$, which with MLRC forces $w_1^* \le \dots \le w_n^*$.
- **Summation by parts for CDFC concavity (Lemma 4):** proving that for any nondecreasing sequence $v_j = u(w_j^*)$, the second derivative $\sum_{j=1}^n v_j p_j''(a)$ equals $-\sum_{k=1}^{n-1} F_k''(a)(v_{k+1} - v_k) \le 0$ whenever $F_k'' \ge 0$, ensuring global IC at $a^*$.
- **Binding first-order IC at interior optima (Lemma 5) and interior equivalence (Corollaries 1–2):** proving that any solution to the doubly-relaxed program with $a^* < \bar{a}$ satisfies $\sum_j u(w_j^*) p_j'(a^*) = 1$, establishing equivalence of the doubly-relaxed, relaxed, and unrelaxed programs for $a^* \in (\underline{a}, \bar{a})$.

## Sources

- William P. Rogerson, "The First-Order Approach to Principal-Agent Problems", *Econometrica* 53(6):1357–1367, 1985, [doi:10.2307/1913212](https://doi.org/10.2307/1913212), Section 2 (Assumptions (A.1)–(A.8), Equation (2.4), and footnote 5, pp. 1358–1359), Section 4 (MLRC and CDFC, pp. 1361–1363), and Section 5 (Assumptions (A.9)–(A.10), Proposition 1, Corollaries 1–3, and Lemmas 2–5, pp. 1362–1367).
