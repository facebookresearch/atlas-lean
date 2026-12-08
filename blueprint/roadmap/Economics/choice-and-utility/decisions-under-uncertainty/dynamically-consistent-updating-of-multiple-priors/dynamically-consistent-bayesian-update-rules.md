# Characterization of dynamically consistent Bayesian update rules

*Setting.* Let $Z$ be a set of consequences and $X$ the set of simple lotteries on $Z$; let $S$ be a set of states with an algebra $\Sigma$, and $\mathcal A$ the set of $\Sigma$-measurable bounded acts $f : S \to X$ (constant acts identified with lotteries); $fEh$ equals $f$ on $E$ and $h$ on $E^c$. $P^W$ is the set of weak orders on $\mathcal A$ and $P^{MEU}$ the set of nondegenerate maxmin expected utility preferences: for $\succsim \in P^{MEU}$ there are a compact convex set $C$ of finitely additive probabilities and a von Neumann–Morgenstern utility $u : X \to \mathbb R$ with $f \succsim g$ iff

$$\min_{q \in C} \int u \circ f\, dq \ge \min_{q \in C} \int u \circ g\, dq,$$

where $C$ is unique and $u$ unique up to positive affine transformations. $N(\succsim)$ is the set of events $E$ with $q(E) > 0$ for all $q \in C$; $\Delta(E)$ is the set of finitely additive probabilities giving $E^c$ weight $0$, and $q_E$ is the Bayesian conditional of $q$ on $E$. $\mathcal B$ is the set of nonempty convex compact sets of acts (sup norm over states, Euclidean distance on lotteries). $T$ is the set of quadruples $(\succsim, E, g, B)$ with $\succsim \in P^{MEU}$, $E \in N(\succsim)$, $B \in \mathcal B$ and $g \in B$ with $g \succsim f$ for all $f \in B$. An *update rule* is a function $U : T \to P^W$, written $(\succsim, E, g, B) \mapsto \succsim_{E,g,B}$.

$\mathcal U^{Bayes}$ is the set of update rules such that, for each quadruple in $T$, $\succsim_{E,g,B}$ is a maxmin expected utility preference with the same utility $u$ (up to normalization) and a nonempty closed convex set $C_{E,g,B} \subseteq \{q_E : q \in C\}$. An update rule satisfies *dynamic consistency* (DC) if for every $(\succsim, E, g, B) \in T$ and every $f \in B$ with $f = g$ on $E^c$, $g \succsim_{E,g,B} f$. For a quadruple let

$$Q_{E,g,B} = \Big\{q \in C : \int u \circ g\, dq \ge \int u \circ f\, dq \text{ for all } f \in B \text{ with } f = g \text{ on } E^c\Big\}$$

and $Q^E_{E,g,B} = \{q_E : q \in Q_{E,g,B}\}$.

**Theorem.** An update rule in $\mathcal U^{Bayes}$ satisfies DC if and only if for every $(\succsim, E, g, B) \in T$,

$$Q^E_{E,g,B} \cap \arg\min_{q \in C_{E,g,B}} \int u \circ g\, dq \ne \emptyset.$$

## Depends on

None beyond the definitions on this page.

## Proof depends on

In the source's proof of Proposition 1 (Appendix B.1), the converse uses the separation argument of Lemma 3 (convex separation for bounded measurable acts with finitely additive measures as normals).

## Sources

- E. Hanany and P. Klibanoff, "Updating preferences with multiple priors", *Theoretical Economics* 2 (2007), 261–298, <https://www.econometricsociety.org/publications/theoretical-economics/2007/09/05/Updating-preferences-with-multiple-priors>, Section 2.1 (Anscombe–Aumann framework, $P^W$, $P^{MEU}$, $N(\succsim)$, $\Delta(E)$, Bayesian conditionals, feasible sets, quadruples and update rules, Definitions 1–2 with footnote 9), Section 2.2 (Axiom DC, Definition 3, Definition 4, Proposition 1). The source writes the preference as $\trianglerighteq$.
