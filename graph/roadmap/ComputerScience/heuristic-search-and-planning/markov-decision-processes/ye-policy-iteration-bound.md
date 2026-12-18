# Ye's common bound for Howard's policy iteration and Simplex-PI

Consider a discounted Markov decision process with $n\ge 1$ states, nonempty finite action
sets $A_i$, $m=\sum_i |A_i|$ state-action pairs, stochastic transitions, real transition
rewards and discount $0<\gamma<1$. Start from any deterministic stationary policy.
Use either Howard's rule (switch at every state with positive gain) or Simplex-PI
(switch at one state of largest positive gain).

For either choice the number of policy updates before reaching the optimal value in every
state is at most

$$
(m-n)\left\lceil\frac{n}{1-\gamma}\log\left(\frac{n^2}{1-\gamma}\right)\right\rceil,
$$

where $\log$ denotes the natural logarithm. For each fixed $\gamma$ both algorithms are
strongly polynomial in the arithmetic sense: given the transition and reward tables,
the number of exact arithmetic operations is polynomial in $n$ and $m$ alone, independent
of the bit lengths of the entries when they are rational.

## Depends on

- [Switching rules for discounted policy iteration](discounted-policy-switches.md)
- [Markov decision process](../value-iteration/mdp.md)
- [Stochastic Markov decision process](../value-iteration/stochastic.md)
- [Policy iteration](../policy-iteration/policy-iteration.md)
- [Value of a policy](../value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../value-iteration/optimal-value.md)

## Proof depends on

- [LP formulation and occupancy-measure duality](lp-formulation-and-occupancy-measure-duality.md)
- [Simplex dictionaries and pivoting](../../algebraic-and-numerical-algorithms/simplex-dictionaries-and-pivot-rules/simplex-dictionaries.md)

## Sources

- B. Scherrer, [*Improved and Generalized Upper Bounds on the Complexity of Policy Iteration*](https://arxiv.org/pdf/1306.0386v4), arXiv:1306.0386v4 (2016), §1, pp. 1–3 and footnote 2 for the two rules, §2, p. 3, Theorem 1 with the paragraphs before and after it, for the ceiling bound, the fixed-discount complexity and the linear-programming proof, credited there to Ye.
- Y. Ye, [*The Simplex and Policy-Iteration Methods Are Strongly Polynomial for the Markov Decision Problem with a Fixed Discount Rate*](https://web.stanford.edu/~yyye/SimplexMDP4.pdf), author's second revision, §§3.1–3.2 and §4, Theorem 4.2 and Corollary 4.1 (not read; unverified).
