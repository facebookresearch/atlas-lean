# Characterization of dynamically consistent Bayesian update rules

*Setting.* All sets of states and prizes are finite. Let $Z$ be a finite set of consequences and $X$ the set of lotteries on $Z$, that is, the probability vectors in $\mathbb R^Z$. Let $S$ be a finite set of states. Every subset of $S$ is an event, and $\mathcal A$ is the set of all acts $f : S \to X$; $fEh$ equals $f$ on $E$ and $h$ on $E^c$. A prior is a probability vector $q$ on $S$, a point of the simplex $\Delta(S) \subset \mathbb R^S$. Sets of priors and sets of acts carry the topology and the convex structure of $\mathbb R^S$ and of $\mathbb R^{S \times Z}$.

$P^{MEU}$ is the set of nondegenerate maxmin expected utility preferences: for $\succsim \in P^{MEU}$ there are a nonempty compact convex set $C$ of priors and a non-constant utility $u$ on $Z$, extended to $X$ by expectation, with $f \succsim g$ iff

$$\min_{q \in C} \int u \circ f\, dq \ge \min_{q \in C} \int u \circ g\, dq,$$

where $\int u \circ f\, dq = \sum_{s \in S} q(s)\, u(f(s))$. $N(\succsim)$ is the set of events $E$ with $q(E) > 0$ for all $q \in C$, and for such $E$, $q_E$ is the Bayesian conditional of $q \in C$ on $E$, the prior with $q_E(s) = q(s)/q(E)$ for $s \in E$ and $q_E(s) = 0$ for $s \notin E$. $\mathcal B$ is the set of nonempty convex compact sets of acts. $T$ is the set of quadruples $(\succsim, E, g, B)$ with $\succsim \in P^{MEU}$, $E \in N(\succsim)$, $B \in \mathcal B$ and $g \in B$ with $g \succsim f$ for all $f \in B$. An *update rule* is a function $U : T \to P^{MEU}$, written $(\succsim, E, g, B) \mapsto \succsim_{E,g,B}$.

$\mathcal U^{Bayes}$ is the set of update rules such that, for each quadruple in $T$, $\succsim_{E,g,B}$ has the same utility $u$ and a nonempty closed convex set $C_{E,g,B} \subseteq \{q_E : q \in C\}$. An update rule satisfies *dynamic consistency* (DC) if for every $(\succsim, E, g, B) \in T$ and every $f \in B$ with $f = g$ on $E^c$, $g \succsim_{E,g,B} f$. For a quadruple let

$$Q_{E,g,B} = \Big\{q \in C : \int u \circ g\, dq \ge \int u \circ f\, dq \text{ for all } f \in B \text{ with } f = g \text{ on } E^c\Big\}$$

and $Q^E_{E,g,B} = \{q_E : q \in Q_{E,g,B}\}$.

**Theorem.** An update rule in $\mathcal U^{Bayes}$ satisfies DC if and only if for every $(\succsim, E, g, B) \in T$,

$$Q^E_{E,g,B} \cap \arg\min_{q \in C_{E,g,B}} \int u \circ g\, dq \ne \emptyset.$$

## Depends on

None beyond the definitions on this page.

## Proof depends on

In the source's proof of Proposition 1 (Appendix B.1), the converse uses the separation argument of Lemma 3 (convex separation for bounded measurable acts with finitely additive measures as normals); for finite $S$ and $Z$ this is separation of convex sets in $\mathbb R^{S}$.

## Remarks

The source proves the equivalence in a wider setting, which the theorem above does not claim: an arbitrary state set with an algebra $\Sigma$ of events, bounded $\Sigma$-measurable acts into the simple lotteries on an arbitrary consequence set, finitely additive priors, and update rules with values in all weak orders on acts.

## Sources

- E. Hanany and P. Klibanoff, "Updating preferences with multiple priors", *Theoretical Economics* 2 (2007), 261–298, <https://www.econometricsociety.org/publications/theoretical-economics/2007/09/05/Updating-preferences-with-multiple-priors>, Section 2.1 (Anscombe–Aumann framework, $P^W$, $P^{MEU}$, $N(\succsim)$, $\Delta(E)$, Bayesian conditionals, feasible sets, quadruples and update rules, Definitions 1–2 with footnote 9), Section 2.2 (Axiom DC, Definition 3, Definition 4, Proposition 1). The source writes the preference as $\trianglerighteq$.
