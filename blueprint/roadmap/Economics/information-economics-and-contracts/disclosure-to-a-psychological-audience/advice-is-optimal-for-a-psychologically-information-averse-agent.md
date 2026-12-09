# Advice is optimal for a psychologically information-averse agent

In [an agent with psychological preferences](agent-with-psychological-preferences.md), a *recommendation policy* is a signal whose messages are actions: a measurable $\alpha : \Theta \to \Delta A$, where $\alpha(\cdot \mid \theta)$ is the distribution of the recommended action in state $\theta$. Let $\beta(\cdot \mid a)$ be the agent's posterior belief after recommendation $a$, and let $Q \in \Delta(A \times \Delta \Theta)$ be the induced joint distribution of the recommended action and the posterior. The recommendation policy is *incentive compatible* if $a \in \arg\max_{b \in A} u(b, \nu)$ for $Q$-almost every $(a, \nu)$, and its value is $\int u(a, \nu)\, dQ(a, \nu)$.

1. Let $p \in \mathcal R(\mu)$ have finite support. If the agent is psychologically information-averse, there is an incentive-compatible recommendation policy whose value is at least $\int U\, dp$.
2. If the agent is psychologically information-averse, there is an incentive-compatible recommendation policy whose value equals the value $\max_{q \in \mathcal R(\mu)} \int U\, dq$ of an optimal policy.

## Proof sketch

For part 1, choose $a^*(\nu) \in \arg\max_a u(a, \nu)$ for each $\nu$ in the finite support $S_p$ of $p$, and recommend $a^*(\nu)$ whenever the realized posterior is $\nu$. The posterior after recommendation $a$ is the $p$-weighted mean $t_a$ of $\{\nu \in S_p : a^*(\nu) = a\}$, and the induced policy $q$ puts mass $p(\{\nu : a^*(\nu) = a\})$ on $t_a$. For each recommended $a$, let $q_a \in \mathcal R(\mu)$ agree with $p$ outside this group and put the group's mass on $t_a$; then $p \succeq_B q_a$, and psychological information aversion applied with the action $a$ gives $\int u(a, \cdot)\, dp \le \int u(a, \cdot)\, dq_a$. The two integrals differ only on the group, so

$$
\sum_{\nu : a^*(\nu) = a} p(\nu)\, u(a, \nu) \le p(\{\nu : a^*(\nu) = a\})\, u(a, t_a).
$$

Summing over $a$, following the recommendations is worth at least $\int U\, dp$. If $a^*$ is injective on $S_p$, then $q = p$ and following the recommendations is optimal, so the policy is incentive compatible. Otherwise $q$ has fewer support points than $p$ and at least the same value, since $U(t_a) \ge u(a, t_a)$; repeating the step with $q$ in place of $p$ ends after fewer than $|S_p|$ steps with an incentive-compatible recommendation policy.

For part 2 the source applies the same construction to an optimal policy of arbitrary support, which needs (i) the existence of an optimal policy (Section III of the source); (ii) a measurable selection of the best-response correspondence (C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, 1999, Theorem 8.13); and (iii) the equivalence of garbling with the Blackwell order (the source's Appendix Lemma 1).

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

None.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section V, Theorem 2, with its proof in Appendix D (Claim 1 and the remark after the proof, which gives the construction of part 1 for finite-support policies). Read in the published version.
