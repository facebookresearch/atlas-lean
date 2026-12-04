
# Complementary slackness verifies a planning solution

In the [planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md), fix an employment bound $\bar L > 0$ at least as large as the given initial employment of every firm, and multipliers $\mu(z^t) \ge 0$, one for each aggregate history, with $\bar\mu = \sup_{z^t} \mu(z^t) < \infty$. Let $G = (G_t)_{t \ge 0}$ be functions $G_t \colon [0, \bar L] \times X \times Z^{t+1} \to \mathbb R$ with $\|G\| = \sup_t \sup |G_t| < \infty$ that satisfy, for all $t$, $L \in [0, \bar L]$, $x \in X$ and $z^t$,

$$G_t(L, x, z^t) = \sup \Bigl\{ x z_t F(L) - b L - f - C(V, L, x z_t) - \mu(z^t) \bigl[ L + \lambda(m) V \bigr] + \beta (1 - \delta)\, \mathbb E_t\, G_{t+1}\bigl( (1 - s) L + m V,\ x^+,\ z^{t+1} \bigr) \Bigr\},$$

where $\mathbb E_t$ averages over $x^+$ with probabilities $\pi(x^+ \mid x)$ and over $z_{t+1}$ with probabilities $\psi(z_{t+1} \mid z_t)$, and the supremum is over $\delta \in [\delta_0, 1]$, $s \in [s_0, 1]$, $V \ge 0$ and $m \in [0, 1)$ with $(1 - s) L + m V \le \bar L$.

For an allocation write

$$O(x^a, z^t) = x_a z_t F(L(x^a, z^t)) - b L(x^a, z^t) - f - C(V(x^a, z^t), L(x^a, z^t), x_a z_t)$$

for a firm's net output. Call an allocation *admissible* if every firm's employment lies in $[0, \bar L]$ and

$$\sum_{t \ge 0,\, z^t} \beta^t \psi(z^t) \Bigl[ K(z_t) N_0(z^t) + \sum_{a \ge 0,\, x^a} N(x^a, z^t) \bigl( |O(x^a, z^t)| + L(x^a, z^t) + \lambda(m(x^a, z^t))\, V(x^a, z^t) \bigr) \Bigr] < \infty.$$

Let $A$ be an admissible allocation that satisfies the laws of motion and the resource constraint, and suppose that:

1. (firm optimality) at every $(x^a, z^t)$, the policies of $A$ attain the supremum above at the state $(L(x^a, z^t), x_a, z^t)$;
2. (entry) $\sum_{x \in X} \pi_0(x)\, G_t(0, x, z^t) \le K(z_t)$ for every $z^t$, with equality whenever $N_0(z^t) > 0$;
3. (resources) the resource constraint binds wherever the multiplier is positive: $\mu(z^t) \bigl(1 - u(z^t)\bigr) = 0$ for every $z^t$, where

    $$u(z^t) = \sum_{a, x^a} N(x^a, z^t) \bigl[ L(x^a, z^t) + \lambda(m(x^a, z^t))\, V(x^a, z^t) \bigr]$$

    is the resource use in history $z^t$.

Then the planning objective at $A$ is at least its value at every admissible allocation that satisfies the laws of motion and the resource constraint from the same initial firms.

## Depends on

- [Planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md)

## Proof depends on

The proof is a weak-duality argument; it cites no outside theorem. Write $S(A)$ for the planning objective, $u$ for resource use as in condition 3, and

$$\phi(x^a, z^t) = O(x^a, z^t) - \mu(z^t)\bigl[L(x^a, z^t) + \lambda(m(x^a, z^t))\, V(x^a, z^t)\bigr]$$

for a firm's flow net of the social cost of its workers.

*Step 1: a firm's value is at most $G$.* Follow one firm from the state $(L, x)$ at $(t, z^t)$ under any policies that keep its employment in $[0, \bar L]$. Weight the date-$\tau$ flow by $\beta^{\tau - t}$, by the survival probability $\prod_{k=t}^{\tau-1} (1 - \delta_k)$ and by the conditional probabilities of the idiosyncratic and aggregate histories, and call the resulting series the firm's value $v$. Iterating the supremum equation $T$ times gives

$$G_t(L, x, z^t) \ge v_T + R_T, \qquad |R_T| \le \beta^T \|G\|,$$

where $v_T$ is the sum of the first $T$ weighted flows and $R_T$ is the weighted expectation of $G_{t+T}$. If the series $v$ converges absolutely, letting $T \to \infty$ gives $v \le G_t(L, x, z^t)$. When the policies attain the supremum at every state reached, each step holds with equality, so $v = G_t(L, x, z^t)$.

*Step 2: regrouping by cohort.* For an admissible allocation $A'$, the laws of motion give each firm mass as an entry mass $\pi_0(x_0) N_0'(z^{t-a})$, or a given initial mass, times survival probabilities and idiosyncratic transition probabilities; $\psi(z^t) = \psi(z^{t-a}) \psi(z^t \mid z^{t-a})$ supplies the aggregate ones. Admissibility makes the double series absolutely convergent, so it can be summed cohort by cohort:

$$\sum_{t, z^t} \beta^t \psi(z^t) \Bigl[ -K(z_t) N_0'(z^t) + \sum_{a, x^a} N'(x^a, z^t)\, \phi'(x^a, z^t) \Bigr] = \sum_{t, z^t} \beta^t \psi(z^t) N_0'(z^t) \Bigl[ -K(z_t) + \sum_{x} \pi_0(x)\, v'_{t,x,z^t} \Bigr] + \sum_{\text{initial firms}} (\text{mass})\, \psi(z_0)\, v'_{\text{init}},$$

where $v'$ are the values of the cohorts' firms under $A'$ in the sense of Step 1, and the last sum runs over the given initial firms.

*Step 3: the comparison.* Let $A'$ be admissible and feasible. Since $\mu \ge 0$ and $u'(z^t) \le 1$,

$$S(A') = \sum_{t, z^t} \beta^t \psi(z^t) \Bigl[ -K N_0' + \sum N' \phi' \Bigr] + \sum_{t, z^t} \beta^t \psi(z^t) \mu(z^t) u'(z^t) \le \sum_{t, z^t} \beta^t \psi(z^t) \Bigl[ -K N_0' + \sum N' \phi' \Bigr] + \Sigma_\mu,$$

where $\Sigma_\mu$ is the discounted sum of the multipliers, finite because they are bounded:

$$\Sigma_\mu = \sum_{t, z^t} \beta^t \psi(z^t) \mu(z^t) \le \frac{\bar\mu}{1 - \beta}.$$

By Steps 2 and 1, the first sum is at most

$$\sum_{t, z^t} \beta^t \psi(z^t) N_0'(z^t) \Bigl[ -K(z_t) + \sum_x \pi_0(x)\, G_t(0, x, z^t) \Bigr] + \sum_{\text{initial firms}} (\text{mass})\, \psi(z_0)\, G_0(\cdot).$$

By the entry condition each bracket is at most $0$, and it is $0$ wherever $N_0(z^t) > 0$; so replacing $N_0'$ by $N_0$ does not decrease the sum. For $A$ itself, Steps 1 and 2 hold with equality by firm optimality, and the resource condition gives $\sum \beta^t \psi \mu u = \Sigma_\mu$. So the resulting bound, plus $\Sigma_\mu$, equals $S(A)$, and $S(A') \le S(A)$.

## Sources
- L. Kaas and P. Kircher, "Efficient firm dynamics in a frictional labor market", *American Economic Review* 105(10):3030–3060, 2015, <https://doi.org/10.1257/aer.20131702> (version read: the authors' peer-reviewed accepted manuscript in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/files/19360210/Efficient_Firm_Dynamics.pdf>): Appendix A, the recursive equations (56), Lemma A.4(b) with condition (57), and the converse part of its proof. This page derives the converse for the model as stated on the planning-problem page. Complementary slackness for the resource constraint (condition 3), the bounded multipliers, the employment bound $\bar L$ in the supremum and the admissible class are this page's hypotheses. The weak-duality argument follows the structure of the source's proof.
