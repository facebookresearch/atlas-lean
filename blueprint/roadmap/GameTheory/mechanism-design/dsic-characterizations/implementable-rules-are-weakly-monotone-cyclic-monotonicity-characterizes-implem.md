# Rochet's characterization of implementability

Let the agents $I$, the alternatives $A$, the valuation sets $V_i$ and the social choice rule $f$ be as for [weak and cyclic monotonicity](weak-monotonicity-and-cyclic-monotonicity-of-social-choice-rules.md). A payment rule gives each agent $i$ and each reported profile $b$ a real payment $p_i(b)$ charged to agent $i$; payments may be negative, and no participation (individual rationality) or revenue condition is imposed. The rule $f$ is *implementable in dominant strategies* if some payment rule makes it incentive compatible: for every agent $i$, every profile $v$, in which $v_i$ is agent $i$'s true valuation and $v_{-i}$ the others' reports, and every report $w \in V_i$,

$$v_i(f(w, v_{-i})) - p_i(w, v_{-i}) \le v_i(f(v)) - p_i(v).$$

**Theorem.** A social choice rule is cyclically monotone if and only if there exist real payments making it dominant-strategy incentive compatible. No convexity, finiteness or connectedness of the valuation sets, and no finiteness of the outcome set, is required.

## Proof sketch

Fix an agent $i$ and reports $b_{-i}$ of the others, write $f_i(w) = f(w, b_{-i})$ and $q(w) = p_i(w, b_{-i})$, and let $\ell(w, v) = v(f_i(v)) - v(f_i(w))$ be the gain of the step from report $w$ to report $v$. At this slice, incentive compatibility of true valuation $v$ against the report $w$ is exactly $q(v) - q(w) \le \ell(w, v)$. These are difference constraints on the graph whose vertices are agent $i$'s reports, with an edge from each report $w$ to each report $v$ of length $\ell(w, v)$.

*Necessity.* Summing $q(v^{j+1}) - q(v^j) \le \ell(v^j, v^{j+1})$ along a closed sequence $v^0, \dots, v^k = v^0$ cancels the payments and leaves $0 \le \sum_j \ell(v^j, v^{j+1})$. [Weak monotonicity follows](is-weakly-monotone-2.md) by taking two steps.

*Sufficiency (Rochet's construction).* If $V_i$ is empty there is nothing to define. Otherwise fix an anchor $a \in V_i$ and let $q(v)$ be the infimum, over all finite sequences of reports $a = c^0, c^1, \dots, c^n = v$, of $\sum_{j < n} \ell(c^j, c^{j+1})$. Appending the step from $v$ back to $a$ closes such a sequence, so cyclic monotonicity bounds each of these sums below by $-\ell(v, a)$ and the infimum is a real number; no sequence need attain it, since $V_i$ may be infinite. Extending a sequence that ends at $w$ by the step to $v$ gives $q(v) \le q(w) + \ell(w, v)$, which is incentive compatibility, and $q(a) = 0$. Choosing such $q$ separately for each agent and each $b_{-i}$ defines the payments. Another anchor, or a constant added for each agent and each $b_{-i}$, gives payments that also work, and they are signed.

When $f$ assigns lotteries over finitely many alternatives and a valuation values a lottery $z$ at its expectation $\sum_{a \in A} v(a) z_a$, the same argument with these expectations in $\ell$ gives Rochet's theorem in the form of Ashlagi et al.

## Sources

- J.-C. Rochet, "A necessary and sufficient condition for rationalizability in a quasi-linear context", *Journal of Mathematical Economics* 16(2) (1987), 191–200.
- I. Ashlagi, M. Braverman, A. Hassidim and D. Monderer, "Monotonicity and implementability", *Econometrica* 78(5) (2010), 1749–1772, §2, pp. 1751–1752: the payment function and implementability (1), monotonicity (2) derived from (1), cyclic monotonicity (3) and Theorem 1 (Rochet), for one agent, finitely many alternatives, lotteries and an arbitrary domain of valuations.
- Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Algorithmic Game Theory, Cambridge University Press, 2007, §9.5.2, Definition 9.28.
- Ron Lavi, "Computationally Efficient Approximation Mechanisms", Algorithmic Game Theory, Cambridge University Press, 2007.
