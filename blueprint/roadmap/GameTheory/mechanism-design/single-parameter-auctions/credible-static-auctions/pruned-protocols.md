# Pruned protocols

In the [credible-protocol framework](credible-protocols.md), write $z(\sigma_N)$ for the terminal history reached under the interim strategy profile $\sigma_N$, $x^G(\sigma_N)$ for its outcome, $P(h)$ for the agent who plays at $h$, $Z$ for the terminal histories and $\mathrm{succ}(h)$ for the immediate successors of $h$. A protocol $(G, S_N)$ is *pruned* if for every history $h$:

1. some type profile reaches it: $h \preceq z(S_N(\theta_N))$ for some $\theta_N$;
2. if $h \notin Z$, then $|\mathrm{succ}(h)| \ge 2$;
3. if $h \notin Z$ and $i = P(h)$, there are $\theta_i, \theta'_i, \theta_{-i}$ with $h \prec z(S_N(\theta_i, \theta_{-i}))$, $h \prec z(S_N(\theta'_i, \theta_{-i}))$ and $x^G(S_N(\theta_i, \theta_{-i})) \neq x^G(S_N(\theta'_i, \theta_{-i}))$.

So no history is off the path of play at every type profile, every agent called to play has a real choice, and an agent is called only when two of his types still compatible with play can lead to different outcomes. With a finite type space and a full-support prior, every information set of a pruned protocol is reached with positive probability.

## Depends on

- [Credible protocols](credible-protocols.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 2.2, Definition 2 and the paragraph after Proposition 1 (pp. 431–432).
