# Monotone rules with agent-optimal actions are implementable when signals are uninformative

In [the orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md), suppose hypotheses 1–3 of [the pure-adverse-selection implementation result](monotone-decision-rules-are-implementable-under-pure-adverse-selection.md) hold, that the distribution of each signal $s_t$ does not depend on $f_t(\theta_t, a_t)$, that there is $K$ with $\partial_{a_t} f_t \ne 0$ and $|\partial_{\theta_t} f_t / \partial_{a_t} f_t| < K$ for $t = 1, \dots, T$, and that for each $t$ the flow utility $\tilde u_t$ is twice continuously differentiable with

1. $\partial_{a_t}^2 \tilde u_t < 0$;
2. $\partial_{\theta_t} \partial_{a_t} \tilde u_t \ge 0$;
3. $$\partial_{a_t} \tilde u_t(\theta_t, a_t, x^t) \ge \partial_{a_t} \tilde u_t(\theta_t, a_t, \hat x^t)$$

    whenever $x^t \ge \hat x^t$ componentwise;

and that $a \mapsto \tilde u_t(\theta_t, a, x^t)$ attains its maximum on $A_t$ for every $(\theta_t, x^t)$, at the unique point $a_t^*(\theta_t, x^t)$. Then every decision–action rule $(\tilde x, \tilde a)$, with $\tilde x_t : \Theta^t \to X_t$ increasing and $\tilde a_t(\theta^t) = a_t^*(\theta_t, \tilde x^t(\theta^t))$ for every $t$, is implementable.

## Depends on

- [The orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md)
- [Monotone decision rules are implementable under pure adverse selection](monotone-decision-rules-are-implementable-under-pure-adverse-selection.md)

## Proof depends on

- [Monotone decision rules are implementable under pure adverse selection](monotone-decision-rules-are-implementable-under-pure-adverse-selection.md)
- [Flow utility under the agent-optimal action is increasing and single-crossing](flow-utility-under-the-agent-optimal-action.md)

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 4.1, Assumption 3, the agent-optimal action and Proposition 3 (pp. 123–124). This page is a restricted variant: the source takes each action set compact and the maximizer generically unique, while this page keeps the open action sets of the model, assumes the maximum attained and $\partial_{a_t}^2 \tilde u_t < 0$, and states single crossing in type and action in its twice-differentiable form, reading part (ii) of Assumption 3 with the same decision history on both sides. The source derives Proposition 3 from its Proposition 2 and Lemma 1. Read in the published version (open access).
