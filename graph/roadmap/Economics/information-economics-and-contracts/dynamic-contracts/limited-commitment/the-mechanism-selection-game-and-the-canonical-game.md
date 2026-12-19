# The mechanism-selection game and the canonical game

A principal and an agent interact over $T \le \infty$ periods. Before the game starts the agent observes her type $\theta \in \Theta$, drawn from a full-support distribution $\mu_1$; $\Theta$ is at most countable. Each period an allocation $a \in A$ is determined, and the principal's and the agent's payoffs from $a^T \in A^T$ are bounded measurable functions $W(a^T, \theta)$ and $U(a^T, \theta)$. For each $t \ge 1$ a correspondence $A_t$ gives the measurable set $A_t(a^{t-1})$ of allocations the principal can offer after $a^{t-1}$, and an allocation $a^\ast$, the agent's outside option, is always available. The sets $\Theta$ and $A$ are Polish, with their Borel $\sigma$-algebras, and $\Theta$ is compact.

A *mechanism* is a triple $(M, S, \varphi)$ of input messages $M$, output messages $S$ and a measurable $\varphi : M \to \Delta(S \times A)$. The principal is endowed with a collection $\{(M_i, S_i)\}_{i \in I}$ of Polish message sets with $|\Theta| \le |M_i|$, $M_i$ at most countable, and $|\Delta(\Theta)| \le |S_i|$, which contains $(\Theta, \Delta(\Theta))$; $\mathcal M_I$ is the set of all mechanisms with message sets from the collection. The *mechanism-selection game* $G_I$ runs as follows in each period $t$. Both players observe a public randomization $\omega \sim U[0, 1]$; the principal offers a mechanism $M_t \in \mathcal M_I$ with $\varphi_{M_t}(S_{M_t} \times A_t(a^{t-1}) \mid m) = 1$ for all inputs $m$; the agent decides whether to participate; if she does not, $a^\ast$ is implemented; if she does, she sends an input message, unobserved by the principal, and an output message and an allocation are drawn from $\varphi_{M_t}(\cdot \mid m)$ and observed by both. Public histories record the randomizations, the mechanisms, the participation decisions and the realized output messages and allocations; the agent's private history adds her type and her input messages. The principal's belief at a public history is a distribution over the agent's type and agent history; strategies are measurable behavioral strategies, the agent's being participation and reporting decisions given her private history and the offered mechanism. A *perfect Bayesian equilibrium* (PBE) is an assessment that is sequentially rational and whose beliefs satisfy Bayes' rule where possible. A distribution $\eta \in \Delta(\Theta \times A^T)$ is a *PBE outcome* of $G_I$ if some PBE induces it, and $O^\ast_I$ is the set of PBE outcomes of $G_I$.

The *canonical game* is $G_I$ for $I = \{(\Theta, \Delta(\Theta))\}$, and $O^\ast$ is its set of PBE outcomes. A mechanism $(\Theta, \Delta(\Theta), \varphi)$ is *canonical* if there are transition probabilities $\beta : \Theta \to \Delta(\Delta(\Theta))$ and $\alpha : \Delta(\Theta) \to \Delta(A)$ with

$$
\varphi(\tilde U \times \tilde A \mid \theta) = \int_{\tilde U}\alpha(\tilde A \mid \mu)\,\beta(d\mu \mid \theta)
$$

for all $\theta$ and measurable $\tilde U \subseteq \Delta(\Theta)$, $\tilde A \subseteq A$. An assessment of $G_I$ is *canonical* if for all $t \ge 1$ and all public histories $h^t$:

1. the principal offers canonical mechanisms;
2. for every mechanism $M_t$ in the support of the principal's strategy at $h^t$, (a) every type in the support of the principal's belief at $h^t$ participates, (b) every type $\theta \in \Theta$ reports $\theta$, and (c) when the mechanism outputs $\mu \in \Delta(\Theta)$, the marginal on $\Theta$ of the principal's updated belief is $\mu$;
3. the agent's strategy depends only on her type and the public history.

$O^C$ is the set of outcomes of the canonical game induced by canonical PBE assessments.

## Expansion

Statement prerequisites:

None: the page introduces every object it uses.

Proof prerequisites:

None: the page is a definition.

## Sources

- L. Doval and V. Skreta, "Mechanism design with limited commitment", *Econometrica* 90(4) (2022), 1463–1500, <https://doi.org/10.3982/ECTA16846>, read in the final accepted manuscript of December 10, 2021 (NSF Public Access Repository, <https://par.nsf.gov/biblio/10483160>): Section 2 (pp. 6–11: primitives, technical restrictions, mechanisms with at most countable input message sets, the mechanism-selection game with public randomization, histories, beliefs and strategies, equilibrium outcomes, the canonical game, Definition 1 and Definition 2), with sequential rationality, Bayes' rule where possible and PBE in Appendix A (Definitions A.1–A.3, p. 36).
