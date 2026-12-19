# Seo ambiguity and second-order belief

Dropping reduction of compound lotteries in a setting with lotteries over Anscombe–Aumann acts yields a second-order expected utility representation, and ambiguity aversion then holds exactly when the decision maker is averse to compound objective risk.

**Setting.** Let $S$ be a finite state space, $Z$ a finite prize set, $\mathcal{H}$ the Anscombe–Aumann acts $h:S\to\Delta(Z)$, and $\Delta(\mathcal{H})$ the simple lotteries over acts, with a preference $\succsim$ on $\Delta(\mathcal{H})$. Reduction of compound lotteries is not assumed.

**Theorem (Seo 2009).** If $\succsim$ satisfies the axioms of the paper, then there are a nonconstant expected-utility $u$ on $\Delta(Z)$, a continuous strictly increasing $\phi$, and a probability $\mu$ on $\Delta(S)$ such that

$$
V(P)=\int_{\Delta(S)}\phi\Bigl(\int_{\mathcal{H}}\sum_{s\in S}p(s)\,u(h(s))\,dP(h)\Bigr)\,d\mu(p)
$$

represents $\succsim$. Moreover the agent is ambiguity averse in the Ellsberg sense if and only if $\phi$ is concave, which holds if and only if the agent is averse to compound objective lotteries.

## Expansion

- Apply expected utility to lotteries over acts to get an outer expected utility over second-order beliefs.
- Identify $\phi$ from the evaluation of compound objective lotteries, where reduction fails.
- Show concavity of $\phi$ is equivalent both to Ellsberg-type ambiguity aversion and to aversion to compound risk.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Seo (2009), Ambiguity and Second-Order Belief, Econometrica 77](https://doi.org/10.3982/ecta6727)
