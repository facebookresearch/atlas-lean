# Markov perfect equilibrium of a dynamic oligopoly

A Markov perfect equilibrium (MPE) restricts dynamic oligopoly strategies to depend only on payoff-relevant industry states, requiring every active firm and potential entrant to solve its Bellman equation given rivals' Markov policies.

In an [Ericson–Pakes dynamic industry game](ericson-pakes-dynamic-industry-game.md) with rival-state space $\mathcal{S}_{-1}$, a **Markov strategy** for a firm depends on past history solely through the current payoff-relevant state $(\omega_i, s_{-i})$ and its own current private shock.

A **symmetric Markov perfect equilibrium (MPE)** (Maskin–Tirole 2001; Ericson–Pakes 1995; Doraszelski–Satterthwaite 2010) is a tuple $(\bar{V}^*, x^*, p^{\mathrm{stay}*}, p^{\mathrm{ent}*})$ consisting of a bounded ex-ante value function $\bar{V}^* : \Omega \times \mathcal{S}_{-1} \to \mathbb{R}$, an investment policy $x^*(\omega, s_{-i}) \in [0, \bar{x}]$, a continuation probability $p^{\mathrm{stay}*}(\omega, s_{-i}) \in [0, 1]$, and an entry probability $p^{\mathrm{ent}*}(s) \in [0, 1]$ such that:

1. **Bellman consistency:** $\bar{V}^*$ solves the [incumbent Bellman equation](incumbent-and-entrant-bellman-equations.md) when all rivals follow $\sigma^* = (x^*, p^{\mathrm{stay}*}, p^{\mathrm{ent}*})$;
2. **Optimal investment, exit, and entry:** at every $(\omega, s_{-i}) \in \Omega \times \mathcal{S}_{-1}$ and $s \in \mathcal{S}$, $x^*(\omega, s_{-i})$ maximizes the incumbent continuation objective yielding $W^*(\omega, s_{-i})$, expected post-entry value is $W^{e*}(s) = \beta \mathbb{E}[\bar{V}^*(\omega^e, s'_{-e}) \mid s]$ under $\sigma^*$, and cutoff probabilities satisfy

    $$
    p^{\mathrm{stay}*}(\omega, s_{-i}) = F_\phi\bigl(W^*(\omega, s_{-i})\bigr), \qquad p^{\mathrm{ent}*}(s) = F_\kappa\bigl(W^{e*}(s)\bigr);
    $$

3. **Subgame perfection across all states:** optimality holds at every reachable and unreachable industry state $s \in \mathcal{S}$.

## Depends on

- [Ericson–Pakes dynamic oligopoly industry game](ericson-pakes-dynamic-industry-game.md)
- [Incumbent and entrant Bellman equations in dynamic oligopoly](incumbent-and-entrant-bellman-equations.md)

## Proof depends on

None.

## Sources

- Eric Maskin and Jean Tirole, "Markov Perfect Equilibrium", *Journal of Economic Theory* 100(2):191–219, 2001, [doi:10.1006/jeth.2000.2785](https://doi.org/10.1006/jeth.2000.2785), Sections 2–4 (pp. 193–204).
- Richard Ericson and Ariel Pakes, "Markov-Perfect Industry Dynamics: A Framework for Empirical Work", *The Review of Economic Studies* 62(1):53–82, 1995, [doi:10.2307/2297841](https://doi.org/10.2307/2297841), Sections II.C–II.E (pp. 59–63).
- Ulrich Doraszelski and Mark Satterthwaite, "Computable Markov-perfect industry dynamics", *The RAND Journal of Economics* 41(2):215–243, 2010, [doi:10.1111/j.1756-2171.2010.00097.x](https://doi.org/10.1111/j.1756-2171.2010.00097.x), Section 2 (pp. 220–222).
