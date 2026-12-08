# Mechanisms with evidence and Nash implementation

There are agents $I = \{1,\dots,n\}$, outcomes $A$ and states $\Theta$ with $|A| > 1$ and $|\Theta| > 1$; the state is common knowledge among the agents but unknown to the planner, whose objective is a social choice function $f : \Theta \to A$, a map from states to outcomes rather than from voting profiles as in [social choice functions](../../../social-choice/gibbard-satterthwaite-theorem/social-choice-function.md). In every state agent $i$ chooses evidence $e_i$ from a nonempty set $E_i$, and $E = E_1 \times \cdots \times E_n$. Agent $i$'s utility is $U_i(a, e_i, \theta) \in \mathbb{R}$, bounded above and below in each state. The least-cost evidence sets $E^\ell_i(\theta,a) = \arg\max_{e_i} U_i(a,e_i,\theta)$ are assumed nonempty, and $E^\ell(\theta,a) = \prod_i E^\ell_i(\theta,a)$. Preferences are *separable* if $U_i(a,e_i,\theta) = u_i(a,\theta) - c_i(e_i,\theta)$. A *mechanism* is $(M,g)$ with $M = M_1 \times \cdots \times M_n$ and $g : M \times E \to A$; in state $\theta$ it induces the strategic-form game in which agent $i$ chooses $(m_i,e_i) \in M_i \times E_i$ and receives $U_i(g(m,e),e_i,\theta)$, with pure-strategy Nash equilibria $\mathrm{NE}(M,g,\theta)$. The mechanism *implements* $f$ if, for every $\theta$, (i) $f(\theta)$ is the unique outcome of the Nash equilibria in state $\theta$, that is $\{g(m,e) : (m,e) \in \mathrm{NE}(M,g,\theta)\} = \{f(\theta)\}$, and (ii) every $(m,e) \in \mathrm{NE}(M,g,\theta)$ has $e \in E^\ell(\theta, f(\theta))$.

The environment is *economic* if there are no state $\theta$, outcome $a$ and evidence profile $e$ such that $(a,e_i) \in \arg\max_{(b,e_i')} U_i(b,e_i',\theta)$ for at least $n-1$ agents $i$. The setting is one of *hard evidence* if preferences are separable and, for all $i$, $\theta$, $e_i$, either $c_i(e_i,\theta) = 0$ or $c_i(e_i,\theta) > \sup_a u_i(a,\theta) - \inf_a u_i(a,\theta)$. Evidence $e_i \in E_i$ is *cheap-talk evidence* if $e_i$ $\in \bigcap_{\theta \in \Theta} \bigcap_{a \in A} E^\ell_i(\theta,a)$: it is least-cost evidence whatever the state and the outcome. The standard model without evidence is the case of separable preferences in which all evidence is cheap-talk evidence; then, by the definition of cheap-talk evidence, $E^\ell(\theta,a) = E$ for all $\theta$ and $a$, and part (ii) of implementation holds trivially.

## Depends on

- [Pure-strategy Nash equilibrium](../../../not-yet-classified/part-02/strategic-game/is-nash.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 2 (model, Definitions 1–2, pp. 328–331) and Section 3 (Definition 5, p. 334).
