# Learning by an overconfident agent converges to the stable belief

*Setting.* In each period $t = 0, 1, 2, \dots$ an agent chooses an action $e_t \in (\underline e, \overline e)$ and observes output $q_t = Q(e_t, A, \Phi) + \varepsilon_t$, where $A \in \mathbb R$ is his fixed ability and $\Phi \in (\underline\phi, \overline\phi)$ an unobserved fixed fundamental. The agent's prior $\pi_0$ on $(\underline\phi, \overline\phi)$ is continuous, with finite moments and a bounded density that is positive everywhere there. The noise terms $\varepsilon_t$ are i.i.d., continuously distributed with mean zero and a strictly positive density $f$ for which $(\log f)''$ is strictly negative and bounded below. $Q$ is twice continuously differentiable on $(\underline e, \overline e) \times \mathbb R \times (\underline\phi, \overline\phi)$, $Q$ and its derivatives have polynomial growth in $\phi$ (for each such function $J$ and each $e, a$ there are $\kappa, k, b > 0$ with $|J(e, a, \phi)| \le \kappa|\phi|^k + b$ for all $\phi$), and

$$Q_{ee} < 0,\quad Q_e(\underline e, a, \phi) > 0 > Q_e(\overline e, a, \phi),\quad Q_a > 0,\quad Q_\phi > 0,\quad Q_{e\phi} > 0.$$

Here, and in Assumptions 1 and 2 below, $e$ ranges over $(\underline e, \overline e)$, $a$ over $\mathbb R$ and $\phi$ over $(\underline\phi, \overline\phi)$. The endpoints satisfy $\underline e < \overline e$ and $\underline\phi < \overline\phi$, where $\underline e$ and $\underline\phi$ may be $-\infty$ and $\overline e$ and $\overline\phi$ may be $\infty$; if $\underline e = -\infty$, the condition $Q_e(\underline e, a, \phi) > 0$ means that $Q_e(e, a, \phi) > 0$ for all sufficiently small $e$, and if $\overline e = \infty$, the condition $Q_e(\overline e, a, \phi) < 0$ means that $Q_e(e, a, \phi) < 0$ for all sufficiently large $e$.

The agent is overconfident: he believes with certainty that his ability is $\tilde a > A$, and he updates his belief about the fundamental by Bayes' rule given that belief. For every $e$ there is $\tilde\phi \in (\underline\phi, \overline\phi)$ with $Q(e, A, \Phi) = Q(e, \tilde a, \tilde\phi)$. Each period he chooses $e_t$ myopically, maximizing that period's expected output under his current belief.

Let $e^*(\phi)$ be the action the agent takes when he is certain the fundamental is $\phi$ (the maximizer of $Q(\cdot, \tilde a, \phi)$), and define the *surprise function*

$$\Gamma(\phi) = Q(e^*(\phi), A, \Phi) - Q(e^*(\phi), \tilde a, \phi).$$

A *stable belief* is a Dirac measure at a fundamental $\phi_\infty$ with $\Gamma(\phi_\infty) = 0$. Assume there is a unique stable belief.

- Assumption 1: $Q_{ea} \le 0$.
- Assumption 2: there are constants with $|Q_e| < \kappa_e$, $Q_a \le \overline\kappa_a$, $0 < \underline\kappa_\phi \le Q_\phi \le \overline\kappa_\phi$ and $|Q_{\phi\phi}| \le \overline\kappa_{\phi\phi}$.

**Theorem.** Under Assumptions 1 and 2, the agent's beliefs almost surely converge in distribution to the unique stable belief, the Dirac measure at $\phi_\infty$, and his actions almost surely converge to $e^*(\phi_\infty)$.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

## Sources

- P. Heidhues, B. Kőszegi and P. Strack, "Unrealistic expectations and misguided learning", *Econometrica* 86(4) (2018), 1159–1214, <https://doi.org/10.3982/ECTA14084>, Section 2.1 (setup, footnotes 3–4, Assumption 1), Section 2.3 ($e^*$, surprise function (3), Definition 1 and the standing assumption of a unique stable belief), Section 5.1 (Assumption 2, Theorem 1), pp. 1163–1167 and 1175–1176.
