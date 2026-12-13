# Attribute rules, duplicates and strong richness

Let $S$ be a nonempty set, $\mathcal A$ the collection of finite subsets of $S$, $\mathcal A_+ = \mathcal A \setminus \{\emptyset\}$, $AB = A \cup B$, and $\rho$ a random choice rule on $\mathcal A$, with $\rho_s(A) = \rho(\{s\}, A)$, as on the page [Under richness, independence characterizes the Luce rule](../luce-rule-and-stochastic-preference/luce-rule-characterization-by-independence.md).

*Attribute systems.* An *attribute set* is a nonempty index set $Z$. An *attribute intensity* is a function $\eta : Z \times S \to \{0, 1, 2, \dots\}$, written $\eta^x_s$, such that for each $s \in S$ the set $X_s = \{x \in Z : \eta^x_s > 0\}$ is nonempty and finite, and such that distinct attributes $x \ne y$ have $\{s : \eta^x_s > 0\} \ne \{s : \eta^y_s > 0\}$. Write $\eta^x(A) = \sum_{s \in A} \eta^x_s$ and $X(A) = \{x \in Z : \eta^x(A) > 0\}$. An *attribute value* is a function $w : Z \to (0, \infty)$, with $w(X) = \sum_{x \in X} w_x$ for finite nonempty $X \subseteq Z$. The pair $(w, \eta)$ is an *attribute system*. It *represents* $\rho$ if for all $A \in \mathcal A_+$ and $s \in A$,

$$\rho_s(A) = \sum_{x \in X(A)} \frac{w_x}{w(X(A))} \cdot \frac{\eta^x_s}{\eta^x(A)},$$

and $\rho$ is an *attribute rule* if some attribute system represents it. The intensity $\eta$ is *simple* if every $\eta^x_s \in \{0, 1\}$. An object $s$ is an *archetype* for $x$ if $\eta^x_s = 1$ and $\eta^y_s = 0$ for all $y \ne x$. The system is *complete* if every attribute has at least two archetypes, and $\rho$ is a *complete attribute rule* if a complete attribute system represents it.

*Duplicates and overlap.* For $A, B, C, D \in \mathcal A$:

- $A$ and $B$ are *duplicates*, $A \sim B$, if $\rho_s(AC) = \rho_s(BC)$ for every $C \in \mathcal A$ with $AB \cap C = \emptyset$ and every $s \in C$.
- $A$ and $B$ are *non-overlapping*, $A \perp B$, if $A \sim A'$ and $B \sim B'$ imply $A' \cap B' = \emptyset$ for all $A', B' \in \mathcal A$.
- $B$ is *fine* if for every $A \sim B$ and every partition $\{A_1, \dots, A_n\}$ of $A$ there is a partition $\{B_1, \dots, B_n\}$ of $B$ with $B_i \sim A_i$ for all $i$. Let $\mathcal M$ be the set of fine sets.

*Axioms.*

- *Elimination of duplicates*: $A \sim B' \subseteq B \perp C$ and $s \in C$ imply $\rho_s(BC) = \rho_s(ABC)$.
- *Weak independence*: if $C, D \in \mathcal A_+$ and $AB \perp CD$, then $\rho(A, AC) \ge \rho(B, BC)$ implies $\rho(A, AD) \ge \rho(B, BD)$.
- *Strong richness*: for every $A \in \mathcal A_+$, $C \in \mathcal A$ and $\delta \in (0, 1)$ there are (i) $B \in \mathcal A$ with $B \perp C$ and $\rho(A, AB) = \delta$, and (ii) $D \in \mathcal M$ with $D \cap C = \emptyset$ and $D \sim A$.

## Depends on

- [Under richness, independence characterizes the Luce rule](../luce-rule-and-stochastic-preference/luce-rule-characterization-by-independence.md)

## Sources

- F. Gul, P. Natenzon and W. Pesendorfer, "Random choice as behavioral optimization", *Econometrica* 82(5) (2014), 1873–1912, <https://doi.org/10.3982/ECTA10621>, Section 3: duplicates, non-overlapping sets, elimination of duplicates, weak independence, attribute sets, intensities and values, the identification of attributes with sets of objects, attribute rules (1), simple intensities, archetypes, complete systems, fine sets and strong richness, pp. 1879–1882.
    - The page requires distinct attributes to be had by distinct sets of objects for every $S$; footnote 8 drops this requirement when $S$ is finite.
