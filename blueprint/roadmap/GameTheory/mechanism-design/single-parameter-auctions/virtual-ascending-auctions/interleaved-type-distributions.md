# Interleaved type distributions

In the [discrete-type auction model](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md), with virtual values $\eta_i$ and lowest and highest types $\theta^1_j$ and $\theta^{K_j}_j$, the type distributions $F_N$ are *interleaved* if for all bidders $i \neq j$:

1. no two bidders' types have equal virtual values, $\eta_i(\theta_i) \neq \eta_j(\theta_j)$;
2. no virtual value is zero, $\eta_i(\theta_i) \neq 0$;
3. whenever $\eta_i(\theta_i) < \eta_i(\theta'_i)$ and $\eta_j(\theta^1_j) < \eta_i(\theta'_i) < \eta_j(\theta^{K_j}_j)$, some type $\theta_j$ has $\eta_i(\theta_i) < \eta_j(\theta_j) < \eta_i(\theta'_i)$.

The first two clauses remove ties; the third says every virtual value of $i$ inside the range of $j$'s virtual values has a virtual value of $j$ just below it, which continuum type spaces with continuous densities give but finite type spaces must assume.

## Depends on

- [Ascending auction protocols with discrete types](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.2, Definition 16 and the paragraph before it (p. 444).
