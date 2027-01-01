# Seo ambiguity and second-order belief

Dropping reduction of compound lotteries in a setting with lotteries over Anscombe–Aumann acts yields a second-order expected utility representation, and, when the second-order belief is not degenerate, ambiguity aversion then holds exactly when the decision maker is averse to compound objective risk.

**Setting.** Let $S$ be a finite state space, $Z$ a finite prize set, $\mathcal{H}$ the Anscombe–Aumann acts $h:S\to\Delta(Z)$, and $\Delta(\mathcal{H})$ the simple lotteries over acts, with a preference $\succsim$ on $\Delta(\mathcal{H})$. Reduction of compound lotteries is not assumed.

**Theorem (Seo 2009).** If $\succsim$ satisfies the axioms of the paper, then there are a nonconstant expected-utility $u$ on $\Delta(Z)$, a continuous strictly increasing $\phi$, and a probability $\mu$ on $\Delta(S)$ such that

$$
V(P)=\int_{\mathcal{H}}\int_{\Delta(S)}\phi\Bigl(\sum_{s\in S}p(s)\,u(h(s))\Bigr)\,d\mu(p)\,dP(h)
$$

represents $\succsim$. The lottery $P$ over acts is averaged outside $\phi$, so a constant act $q\in\Delta(Z)$ has value $\phi(u(q))$, and a lottery over constant acts need not be indifferent to its reduction.

The function $\phi$ is concave if and only if the agent is averse to compound objective lotteries: for all $q_1,\dots,q_n\in\Delta(Z)$ and weights $\alpha_i\ge0$ with $\sum_i\alpha_i=1$, the constant act $\sum_i\alpha_iq_i$ is weakly preferred to the lottery that gives the constant act $q_i$ with probability $\alpha_i$. If $\phi$ is concave, the agent is ambiguity averse in the Ellsberg sense. The source's converse needs a nondegenerate $\mu$: when $\mu$ is a point mass, there is no ambiguity and attitudes to it do not restrict $\phi$.

## Expansion

- Apply expected utility to lotteries over acts to get the outer expectation over $h$, and then represent single acts by a second-order expected utility.
- Identify $\phi$ from the evaluation of lotteries over constant acts, where reduction can fail.
- Show that concavity of $\phi$ is equivalent to aversion to compound risk and, for nondegenerate $\mu$, to Ellsberg-type ambiguity aversion.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Seo (2009), Ambiguity and Second-Order Belief, Econometrica 77](https://doi.org/10.3982/ecta6727)
