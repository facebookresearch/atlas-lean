# Empirical content and revealed preference under rationalization with permissibility assumptions

*Setting.* Choice functions, preferences, orders, models underlying a choice function $C$, $\bar\Psi$ (the hereditary constraint functions), anomalous choices and $\mathrm{Rev}$ are as on [the minimum constraint page](minimum-constraint-rationalization.md) and [the empirical content page](empirical-content-of-rationalization-theory.md); permissibility assumptions $\mathcal A$, $\Psi_{\mathcal A}$ and revealed preference under a theory are as on [the identifiability page](identifiable-preferences-are-minimum-constraint-preferences.md). $C$ is *consistent with $\mathcal A$-rationalization* if some model $(P, \psi)$ with $P$ a preference and $\psi \in \Psi_{\mathcal A}$ underlies it, and *consistent with order $\mathcal A$-rationalization* if some such model has $P$ an order. Define $x \mathrel{P_{C,\mathcal A}} y$ to mean $x \ne y$ and either $x \mathrel{\mathrm{Rev}} y$, or $x = C(B)$ and $y \in B \subseteq B'$ for some issue $B$ and some $(y, B') \in \mathcal A$. Two anomalous pairs $(B_1, B_1^*)$ and $(B_2, B_2^*)$ have *reversed* choices if $C(B_1) = C(B_2^*)$ and $C(B_1^*) = C(B_2)$; $C$ satisfies *Irreversibility* if no two anomalous pairs have reversed choices.

**Proposition.** Let $C$ be a choice function and $\mathcal A$ permissibility assumptions.

1. $C$ is consistent with $\mathcal A$-rationalization if and only if $P_{C,\mathcal A}$ is asymmetric, and with order $\mathcal A$-rationalization if and only if $P_{C,\mathcal A}$ is acyclic.
2. If $C$ is consistent with $\mathcal A$-rationalization and $x \ne y$, then $x$ is revealed to be preferred to $y$ under it if and only if $x \mathrel{P_{C,\mathcal A}} y$.
3. If $C$ is consistent with order $\mathcal A$-rationalization and $x \ne y$, then $x$ is revealed to be preferred to $y$ under it if and only if there is a chain $x = z_0, \dots, z_k = y$ with $z_i \mathrel{P_{C,\mathcal A}} z_{i+1}$.
4. $C$ satisfies Irreversibility if and only if it satisfies Weak WARP; and $\mathrm{Rev}$ is asymmetric if and only if $C$ satisfies Irreversibility.

With $\mathcal A = \emptyset$, $P_{C,\emptyset} = \mathrm{Rev}$, and parts 1–3 give the empirical content and revealed-preference statements of the basic and order rationalization theories.

## Depends on

- [Minimum constraint rationalization identifies binary-choice preferences and constraints](minimum-constraint-rationalization.md)
- [A preference order is identifiable exactly when it belongs to a minimum constraint model](identifiable-preferences-are-minimum-constraint-preferences.md)

## Proof depends on

- [Minimum constraint rationalization identifies binary-choice preferences and constraints](minimum-constraint-rationalization.md)
- [Exists topological order](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/dag-supported-coefficient-matrices-of-linear-str/exists-topological-order.md)

Proof.

1. *Every underlying model contains $P_{C,\mathcal A}$.* Let $(P, \psi)$ underlie $C$ with $\psi \in \Psi_{\mathcal A}$ and let $x \mathrel{P_{C,\mathcal A}} y$, $x = C(B)$. If $x \mathrel{\mathrm{Rev}} y$ through the anomalous pair $(B, B^*)$, then $y = C(B^*) \in \psi(B^*) \cap B \subseteq \psi(B)$ by heredity. If $y \in B \subseteq B'$ with $(y, B') \in \mathcal A$, then $y \in \psi(B') \cap B \subseteq \psi(B)$. In both cases $y \in \psi(B)$ and $y \ne C(B)$, so $x \mathrel{P} y$.
2. *A canonical constraint.* Put

    $$\psi_{\mathcal A}^*(B) = \{C(B^*) : B \subseteq B^*,\ C(B^*) \in B\} \cup \{y : (y, B') \in \mathcal A,\ y \in B \subseteq B'\};$$

    it contains $C(B)$. It is hereditary: if $B \subseteq \tilde B$ and $z \in \psi_{\mathcal A}^*(\tilde B) \cap B$, either $z = C(B^*)$ with $\tilde B \subseteq B^*$, so $B \subseteq B^*$; or $z = y$ with $y \in \tilde B \subseteq B'$, so $y \in B \subseteq B'$; either way $z \in \psi_{\mathcal A}^*(B)$. It contains $y$ at $B'$ for each $(y, B') \in \mathcal A$. So $\psi_{\mathcal A}^* \in \Psi_{\mathcal A}$ (part 1 of the minimum constraint page). If $z \in \psi_{\mathcal A}^*(B)$ and $z \ne C(B)$, then $C(B) \mathrel{P_{C,\mathcal A}} z$ (an anomalous pair in the first case); so $(P', \psi_{\mathcal A}^*)$ underlies $C$ for every relation $P' \supseteq P_{C,\mathcal A}$.

3. *Part 1.* If a model with preference $P$ underlies $C$, step 1 gives $P_{C,\mathcal A} \subseteq P$, so $P_{C,\mathcal A}$ is asymmetric, and acyclic when $P$ is an order. Conversely, if $P_{C,\mathcal A}$ is asymmetric, it is a preference and $(P_{C,\mathcal A}, \psi_{\mathcal A}^*)$ underlies $C$; if it is acyclic, it extends to an order on the finite set of alternatives (topological-order page), and that order with $\psi_{\mathcal A}^*$ underlies $C$.
4. *Parts 2 and 3.* "If" is step 1, with transitivity of an order for chains. For "only if", let $P_a = P_{C,\mathcal A} \cup \{(y, x)\}$. If not $x \mathrel{P_{C,\mathcal A}} y$, $P_a$ is asymmetric (as $P_{C,\mathcal A}$ is, by part 1), and $(P_a, \psi_{\mathcal A}^*)$ underlies $C$ without $x \mathrel{P_a} y$. If there is no $P_{C,\mathcal A}$-chain from $x$ to $y$, $P_a$ is acyclic (a cycle would use $(y, x)$, leaving a chain from $x$ to $y$), extends to an order $\bar P$, and $(\bar P, \psi_{\mathcal A}^*)$ underlies $C$ with $y \mathrel{\bar P} x$.
5. *Part 4.* $x \mathrel{\mathrm{Rev}} y$ and $y \mathrel{\mathrm{Rev}} x$ through pairs $(B_1, B_1^*)$, $(B_2, B_2^*)$ means exactly $y = C(B_1^*) = C(B_2)$ and $x = C(B_1) = C(B_2^*)$, reversed choices; this is the second claim. If Weak WARP fails, with $x \ne y$, $\{x, y\} \subseteq B \subseteq \bar B$, $C(\bar B) = C(\{x, y\}) = x$ and $C(B) = y$, then $(\{x, y\}, B)$ and $(B, \bar B)$ are anomalous pairs with reversed choices. Conversely, let two anomalous pairs have reversed choices, $y = C(B_1) = C(B_2^*)$, $x = C(B_1^*) = C(B_2)$. Then $x \ne y$, and $\{x, y\} \subseteq B_1$ and $\{x, y\} \subseteq B_2$ (as $C(B_i^*) \in B_i$). If $C(\{x, y\}) = x$, the chain $\{x, y\} \subseteq B_1 \subseteq B_1^*$ violates Weak WARP; if $C(\{x, y\}) = y$, the chain $\{x, y\} \subseteq B_2 \subseteq B_2^*$ does.

The page's relation $P_{C,\mathcal A}$ relates distinct alternatives only. The constraint $\psi_{\mathcal A}^*$ is the source's $\psi_{C,\mathcal A}$ written without the case split on anomalous super-issues.

## Sources

- V. Cherepanov, T. Feddersen and A. Sandroni, "Rationalization", *Theoretical Economics* 8(3) (2013), 775–800, <https://doi.org/10.3982/TE970>, Appendix A.3: the relation $P_{C,\mathcal A}$, the constraint $\psi_{C,\mathcal A}$, Lemma 1 and Propositions A.1, A.3, A.4 and A.5 with the Irreversibility axiom, pp. 792–794.
