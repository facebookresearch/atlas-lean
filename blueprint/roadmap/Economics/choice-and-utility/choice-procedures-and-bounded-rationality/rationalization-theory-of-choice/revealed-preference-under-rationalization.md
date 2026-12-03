# Revealed preference under rationalization theory

*Setting.* Alternatives $A$ (finite), issues, choice functions, preferences, orders, psychological constraint functions, models $(P, \psi)$ underlying a choice function, rationales, $\psi_{\mathcal R}$, the basic and order rationalization theories, anomalous choices and the relation $\mathrm{Rev}$ are as on [the empirical content page](empirical-content-of-rationalization-theory.md). Given a choice function $C$ consistent with a theory, $x$ is *revealed to be preferred* to $y$ under that theory if $x \mathrel{P} y$ in every model $(P, \psi_{\mathcal R})$ of the theory that underlies $C$.

**Proposition.** Let $C$ be a choice function and $x \ne y$ alternatives.

1. If $C$ is consistent with basic rationalization theory, then $x$ is revealed to be preferred to $y$ under it if and only if $x \mathrel{\mathrm{Rev}} y$.
2. If $C$ is consistent with order rationalization theory, then $x$ is revealed to be preferred to $y$ under it if and only if there is a chain $x = x_0, x_1, \dots, x_n = y$ with $x_i \mathrel{\mathrm{Rev}} x_{i+1}$ for $i = 0, \dots, n-1$.

## Depends on

- [Empirical content of rationalization theory](empirical-content-of-rationalization-theory.md)

## Proof depends on

- [Exists topological order](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/dag-supported-coefficient-matrices-of-linear-str/exists-topological-order.md)

Proof.

1. *Heredity.* Every $\psi_{\mathcal R}$ satisfies: if $B \subseteq B^*$, then $\psi_{\mathcal R}(B^*) \cap B \subseteq \psi_{\mathcal R}(B)$, since a rationale that ranks $z$ above every other option of $B^*$ ranks it above every other option of $B$.
2. *$\mathrm{Rev}$ is revealed.* Let $(P, \psi_{\mathcal R})$ underlie $C$ and let $C(B), C(B^*)$ be anomalous, $B \subseteq B^*$. Then

    $$C(B^*) \in \psi_{\mathcal R}(B^*) \cap B \subseteq \psi_{\mathcal R}(B)$$

    and $C(B^*) \ne C(B)$, so $C(B) \mathrel{P} C(B^*)$. Hence $x \mathrel{\mathrm{Rev}} y$ implies $x \mathrel{P} y$ in every underlying model, and a $\mathrm{Rev}$-chain from $x$ to $y$ implies $x \mathrel{P} y$ in every underlying model with $P$ transitive. This proves "if" in both parts. It also shows that $\mathrm{Rev}$ is asymmetric when $C$ is consistent with basic rationalization theory, and acyclic when $C$ is consistent with order rationalization theory (a $\mathrm{Rev}$-cycle would give a $P$-cycle in an order).

3. *A canonical constraint.* Put $\psi^*(B) = \{C(B^*) : B \subseteq B^*,\ C(B^*) \in B\}$, which contains $C(B)$. It is hereditary: if $B \subseteq \tilde B$ and $z = C(B^*) \in B$ with $\tilde B \subseteq B^*$, then $B \subseteq B^*$ and $z \in \psi^*(B)$. For $z \in \psi^*(B)$ let $R_{B,z} = \{(z, w) : w \in B,\ w \ne z\}$, and let $\mathcal R^*$ be the finite set of these rationales. Then $\psi_{\mathcal R^*} = \psi^*$: $z \in \psi^*(B')$ is rationalized in $B'$ by $R_{B',z}$; conversely, if $R_{B,z}$ rationalizes $z \in B'$, then $B' \setminus \{z\} \subseteq B$, so $B' \subseteq B$ (as $z \in B$) and $z \in \psi^*(B) \cap B' \subseteq \psi^*(B')$.
4. *Models from $\mathrm{Rev}$.* If $z \in \psi^*(B)$ and $z \ne C(B)$, then $z = C(B^*)$ with $B \subseteq B^*$, $z \in B$ and $z \ne C(B)$, so $C(B) \mathrel{\mathrm{Rev}} z$. Hence $(P', \psi_{\mathcal R^*})$ underlies $C$ for every relation $P' \supseteq \mathrm{Rev}$.
5. *"Only if" in part 1.* Suppose $C$ is consistent with basic rationalization theory and not $x \mathrel{\mathrm{Rev}} y$. Let $P_a = \mathrm{Rev} \cup \{(y, x)\}$. It is asymmetric, since $\mathrm{Rev}$ is (step 2) and $(x, y) \notin \mathrm{Rev}$, so $(P_a, \psi_{\mathcal R^*})$ is a model of basic rationalization theory underlying $C$ (step 4) in which $x \mathrel{P_a} y$ fails.
6. *"Only if" in part 2.* Suppose $C$ is consistent with order rationalization theory and there is no $\mathrm{Rev}$-chain from $x$ to $y$. Then $P_a$ is acyclic: $\mathrm{Rev}$ is acyclic (step 2), so a cycle would use $(y, x)$, and the rest of it would be a $\mathrm{Rev}$-chain from $x$ to $y$. By the topological-order page, $P_a$ extends to an order $\bar P$ on the finite set $A$. Then $(\bar P, \psi_{\mathcal R^*})$ is a model of order rationalization theory underlying $C$ (step 4) with $y \mathrel{\bar P} x$, so $x \mathrel{\bar P} y$ fails.

The canonical constraint of step 3 is a simplified form of the source's $\psi_{C,\emptyset}$ (choices from anomalous super-issues together with $C(B)$; the two sets coincide), and steps 3 and 5–6 follow the source's appendix argument with the rationales written out.

## Sources

- V. Cherepanov, T. Feddersen and A. Sandroni, "Rationalization", *Theoretical Economics* 8(3) (2013), 775–800, <https://doi.org/10.3982/TE970>, Section 4.1, Definition 1 (revealed preference under a theory) and Proposition 2, p. 781; proof in the Appendix (Proposition 7, Lemma 1, Proposition A.1 and the proof of Proposition 2), pp. 791–795.
