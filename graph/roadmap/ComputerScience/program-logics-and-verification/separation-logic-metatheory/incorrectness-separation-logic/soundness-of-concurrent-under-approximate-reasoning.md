# Soundness of concurrent under-approximate reasoning

For any instantiation of the parametric concurrent under-approximate separation logic whose view monoid and atomic rules satisfy view-level under-approximate soundness and framing, every derivable concurrent triple $[p]\, C\, [\varepsilon : q]$ is semantically valid: every concrete state in $\lfloor q \rfloor$ is reachable by an actual interleaved execution of $C$ from $\lfloor p \rfloor$.

Specifically, suppose the view monoid $(M, \bullet, u)$ and atomic action axioms satisfy:

1. **Atomic under-approximation**: for every primitive atomic command $\alpha$ with axiom $[p]\, \alpha\, [\varepsilon : q]$, every $\sigma' \in \lfloor q \bullet r \rfloor$ has a predecessor $\sigma \in \lfloor p \bullet r \rfloor$ with $(\alpha, \sigma) \to (\varepsilon, \sigma')$ for all frame views $r \in M$;
2. **Error absorption**: if one branch of $C_1 \parallel C_2$ reaches an $\mathrm{er}$ outcome while the other remains enabled, the parallel composition exhibits a concrete $\mathrm{er}$ trace.

Then by induction on concurrent derivations, the logic is sound for every valid instantiation—guaranteeing for free that any satisfiable error triple $[p]\, C\, [\mathrm{er} : q]$ derived for data races, deadlocks, or concurrent use-after-free witnesses a true positive bug.

## Depends on

- [Concurrent under-approximate separation logic](concurrent-under-approximate-separation-logic.md)
- [Soundness of incorrectness separation logic](soundness-of-incorrectness-separation-logic.md)

## Proof depends on

- [Concurrent under-approximate separation logic](concurrent-under-approximate-separation-logic.md)
- [Soundness of incorrectness separation logic](soundness-of-incorrectness-separation-logic.md)

## Sources

- T. Dinsdale-Young, L. Birkedal, P. Gardner, M. Parkinson and H. Yang, "Views: Compositional Reasoning for Concurrent Programs", *Proceedings of POPL 2013*, ACM, 2013, pp. 287–300, [DOI 10.1145/2429069.2429104](https://doi.org/10.1145/2429069.2429104), Theorem 1 (Parametric Soundness).
- F. Ascari, R. Bruni, R. Gori and F. Ranzato, "Sufficient Incorrectness Logic: SIL and Separation SIL", *Proceedings of the ACM on Programming Languages* 9(POPL), 2025, Article 18, [DOI 10.1145/3704854](https://doi.org/10.1145/3704854), Section 6.
