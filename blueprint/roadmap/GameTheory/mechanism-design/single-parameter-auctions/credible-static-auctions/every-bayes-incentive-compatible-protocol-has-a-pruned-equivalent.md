# Every Bayes incentive-compatible protocol has a pruned equivalent

In the [credible-protocol framework](credible-protocols.md), for every Bayes incentive-compatible protocol $(G, S_N)$ there is a [pruned](pruned-protocols.md) Bayes incentive-compatible protocol $(G', S'_N)$ with the same outcome at every type profile: $x^{G'}(S'_N(\theta_N)) = x^G(S_N(\theta_N))$ for all $\theta_N$.

## Proof sketch

Three transformations, each applied to all offending histories at once, keep Bayes incentive compatibility and the outcome at every type profile. First, delete every history that no type profile reaches: at an earliest such history, the preceding agent takes there an action no type of his that reaches that information set plays, so deleting what follows changes no one's path and removes only deviations. Second, delete every non-terminal history with one successor, with the rest of its information set, automating the forced action. Third, where clause 3 fails at $h$ with $i = P(h)$, every type of $i$ compatible with $h$ leads to the same outcome given the others' types; fix one such type $\theta_i$, delete the later histories where $i$ plays and those not reached when $i$ plays as $\theta_i$, so that play continues as if $i$ had type $\theta_i$. Outcomes are unchanged by the hypothesis, and each agent's set of available deviations only shrinks.

## Depends on

- [Credible protocols](credible-protocols.md)
- [Pruned protocols](pruned-protocols.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 2.2, Proposition 1 (p. 432), and its proof in Appendix B.1 (pp. 449–450).
