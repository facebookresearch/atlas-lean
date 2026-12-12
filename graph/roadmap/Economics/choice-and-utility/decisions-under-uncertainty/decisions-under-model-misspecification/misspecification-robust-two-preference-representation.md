# Representation of misspecification-robust two-preference families

*Setting.* Let $\Sigma$ be a nontrivial algebra of events in a state space $S$, $\Delta$ the set of finitely additive probabilities on $\Sigma$ with the weak* topology, and $\Delta^\sigma \subseteq \Delta$ the countably additive ones. A collection $\mathcal Q$ of compact subsets of $\Delta^\sigma$ is *proper* if it contains every singleton and every doubleton is contained in some member. A map $c : \Delta \times \Delta^\sigma \to [0, \infty]$ is a *divergence* if it is lower semicontinuous, $c(p, q) = 0$ iff $p = q$, and $c(p, q) < \infty$ implies $p \ll q$. Let $X$ be a nonempty convex subset of a vector space and $\mathcal F$ the set of $\Sigma$-measurable simple acts $f : S \to X$, mixed statewise, with consequences identified with constant acts. A *preference* is a relation $\succsim$ on $\mathcal F$ that is reflexive and transitive, monotone ($f(s) \succsim g(s)$ for all $s$ implies $f \succsim g$), c-continuous (for $x, y, z \in X$ the sets $\{\alpha \in [0,1] : \alpha x + (1-\alpha) y \succsim z\}$ and $\{\alpha \in [0,1] : z \succsim \alpha x + (1-\alpha) y\}$ are closed) and nontrivial ($f \succ g$ for some acts). It is *continuous* if the same closedness holds for all acts $f, g, h$ in place of $x, y, z$, and *unbounded* if for $x \succ y$ in $X$ there are $z, z' \in X$ with

$$\tfrac12 z + \tfrac12 y \succsim x \succ y \succsim \tfrac12 x + \tfrac12 z'.$$

For each $Q \in \mathcal Q$ there are two preferences, $\succsim^*_Q$ (mental) and $\succsim_Q$ (behavioral), and $\succsim^*_q$ abbreviates $\succsim^*_{\{q\}}$. A preference $\succsim_Q$ is *rational* if it is complete, solvable (each act is indifferent to some consequence) and risk independent ($x \sim_Q y$ implies $\alpha x + (1-\alpha) z \sim_Q \alpha y + (1-\alpha) z$ for $\alpha \in (0,1)$); it then has an affine utility $u$ on $X$, and for $p \in \Delta$ and $f \in \mathcal F$, $x^p_f$ denotes any consequence with $u(x^p_f) = \int u(f)\, dp$. A continuous preference $\succsim^*_Q$ is a *dominance relation* if it is complete on $X$, complete when $Q$ is a singleton, weakly c-independent (for acts $f, g$, consequences $x, y$ and $\alpha \in (0,1)$, $\alpha f + (1-\alpha) x \succsim^*_Q \alpha g + (1-\alpha) x$ implies $\alpha f + (1-\alpha) y \succsim^*_Q \alpha g + (1-\alpha) y$) and convex ($f \succsim^*_Q h$ and $g \succsim^*_Q h$ imply $\alpha f + (1-\alpha) g \succsim^*_Q h$). Write $f \overset{Q}{=} g$ when $q(f = g) = 1$ for every $q \in Q$, and $x_{f,q}$ for a consequence with $f \sim^*_q x_{f,q}$. The conditions:

- A.1 Consistency: $f \succsim^*_Q g$ implies $f \succsim_Q g$.
- A.2 Caution: for $x \in X$ and $f \in \mathcal F$, not $f \succsim^*_Q x$ implies $x \succsim_Q f$.
- A.3 Objective $Q$-coherence: $f \overset{Q}{=} g$ implies $f \sim^*_Q g$.
- A.4 Subjective $Q$-coherence: for $p \in \Delta$, the implication "$x \succ^*_Q x^p_f$ implies $x \succ_Q f$ for all $f \in \mathcal F$ and $x \in X$" holds if and only if $p$ belongs to the closed convex hull of $Q$.
- A.5 Monotonicity: for $Q' \subseteq Q$ in $\mathcal Q$, $f \succsim^*_Q g$ implies $f \succsim^*_{Q'} g$.
- A.6 $Q$-separability: $f \succsim^*_q g$ for all $q \in Q$ implies $f \succsim^*_Q g$.
- A.7 Lower semicontinuity: for $x \in X$ and $f \in \mathcal F$, $\{q \in \Delta^\sigma : x \succsim^*_q x_{f,q}\}$ is closed.

A family $P_{\mathcal Q} = \{(\succsim^*_Q, \succsim_Q)\}_{Q \in \mathcal Q}$ is *robust* if $\{\succsim^*_Q\}$ satisfies A.5–A.7 and, for each $Q$, $\succsim^*_Q$ is an unbounded dominance relation, $\succsim_Q$ is a rational preference, the pair satisfies A.3 and A.4, and jointly A.1 and A.2.

**Theorem.** Let $\mathcal Q$ be proper and $P_{\mathcal Q}$ a two-preference family. The following are equivalent: (i) $P_{\mathcal Q}$ is robust; (ii) there are an onto affine $u : X \to \mathbb R$ and a divergence $c : \Delta \times \Delta^\sigma \to [0, \infty]$, convex in $p$, such that for each $Q \in \mathcal Q$ and all acts $f, g$,

$$f \succsim^*_Q g \iff \min_{p \in \Delta}\Big\{\int u(f)\, dp + c(p, q)\Big\} \ge \min_{p \in \Delta}\Big\{\int u(g)\, dp + c(p, q)\Big\} \text{ for all } q \in Q,$$

$$f \succsim_Q g \iff \min_{p \in \Delta}\Big\{\int u(f)\, dp + \min_{q \in Q} c(p, q)\Big\} \ge \min_{p \in \Delta}\Big\{\int u(g)\, dp + \min_{q \in Q} c(p, q)\Big\}.$$

Moreover $u$ is unique up to positive affine transformations and, given $u$, $c$ is unique.

*Formalization note.* The Lean declaration requires every member of a proper collection $\mathcal Q$ to be nonempty as well as compact.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

## Sources

- S. Cerreia-Vioglio, L. P. Hansen, F. Maccheroni and M. Marinacci, "Making decisions under model misspecification", *Review of Economic Studies* (2026), <https://doi.org/10.1093/restud/rdaf046>, Section 2.1 (algebra and spaces of probabilities, proper collections, statistical distances and divergences), Section 2.2 (acts, basic conditions, continuity, unboundedness), Section 3.2 (Definitions 1–2, Axioms A.1–A.4), Section 4.1 (Axioms A.5–A.7, Definition 3, Theorem 1). Read in the publisher-hosted accepted manuscript (marked "Accepted manuscript"). 6–9 and 14–20. The source says "$u$ is cardinal", glossed on the page as uniqueness up to positive affine transformations.
