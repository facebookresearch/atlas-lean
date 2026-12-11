# Minimum constraint rationalization identifies binary-choice preferences and constraints

*Setting.* Alternatives $A$ (finite), issues $\mathcal B$, choice functions, preferences (asymmetric relations), orders (complete transitive preferences), psychological constraint functions, models $(P, \psi)$ underlying a choice function $C$, rationales and $\psi_{\mathcal R}$ are as on [the empirical content page](empirical-content-of-rationalization-theory.md). Write $\bar\Psi$ for the set of constraint functions of the form $\psi_{\mathcal R}$. A constraint function $\psi$ is *hereditary* if $B \subseteq B^*$ implies $\psi(B^*) \cap B \subseteq \psi(B)$.

For models $(P, \psi)$ and $(P', \psi')$ that underlie $C$, $(P, \psi)$ is *dominated* by $(P', \psi')$ if $P'$ is an order, $\psi(B) \subseteq \psi'(B)$ for every issue $B$, and the inclusion is strict for some issue. The *minimum constraint theory* $\mathcal M(C)$ is the set of models $(P, \psi)$ with $P$ an order and $\psi \in \bar\Psi$ that underlie $C$ and are not dominated by any model $(P', \psi')$ with $P'$ an order and $\psi' \in \bar\Psi$. Under it, $x$ is *revealed to be preferred* to $y$ if $\mathcal M(C) \ne \emptyset$ and $x \mathrel{P} y$ for every $(P, \psi) \in \mathcal M(C)$. Let $x \mathrel{P_C} y$ mean $x \ne y$ and $C(\{x, y\}) = x$; $C$ is *acyclic* if $P_C$ has no cycle.

**Proposition.** Let $C$ be a choice function.

1. A constraint function is in $\bar\Psi$ if and only if it is hereditary.
2. If $(P, \psi)$ underlies $C$ with $\psi \in \bar\Psi$, then $(P_C, \psi)$ underlies $C$.
3. If some model $(P, \psi)$ with $P$ an order and $\psi \in \bar\Psi$ underlies $C$, then $\mathcal M(C) \ne \emptyset$.
4. If $(P, \psi)$ and $(P, \psi')$ are both in $\mathcal M(C)$, then $\psi = \psi'$.
5. If $C$ is acyclic and some model $(P, \psi)$ with $\psi \in \bar\Psi$ underlies $C$, then $\mathcal M(C) \ne \emptyset$, every model in $\mathcal M(C)$ has preference $P_C$, and so $C(\{x, y\}) = x$ with $x \ne y$ implies that $x$ is revealed to be preferred to $y$ under the minimum constraint theory.

## Depends on

- [Empirical content of rationalization theory](empirical-content-of-rationalization-theory.md)

## Proof depends on

None beyond the statement prerequisites.

1. A rationale that ranks $z$ above every other option of $B^*$ does so on every $B \subseteq B^*$ containing $z$, so every $\psi_{\mathcal R}$ is hereditary. Conversely, let $\psi$ be hereditary; for $z \in \psi(B)$ put $R_{B,z} = \{(z, w) : w \in B,\ w \ne z\}$, and let $\mathcal R$ be the finite set of these rationales. If $z \in \psi(B')$, then $R_{B',z}$ rationalizes $z$ in $B'$. If $R_{B,z}$ rationalizes $z \in B'$, then $B' \setminus \{z\} \subseteq B$, so $B' \subseteq B$ and $z \in \psi(B) \cap B' \subseteq \psi(B')$. So $\psi = \psi_{\mathcal R}$.
2. $P_C$ is asymmetric. Let $z \in \psi(B)$ with $z \ne C(B)$. By heredity, $\psi(\{C(B), z\}) \supseteq \psi(B) \cap \{C(B), z\} = \{C(B), z\}$, so both options are permissible in $\{C(B), z\}$. Since $(P, \psi)$ underlies $C$, $C(B) \mathrel{P} z$, and the choice $c$ from $\{C(B), z\}$ is $P$-above the other option; $c = z$ would give $z \mathrel{P} C(B)$, contradicting asymmetry. So $C(\{C(B), z\}) = C(B)$, that is, $C(B) \mathrel{P_C} z$.
3. The set $S$ of $\psi \in \bar\Psi$ for which some order $P$ makes $(P, \psi)$ underlie $C$ is nonempty and finite (there are finitely many maps from issues to subsets of $A$). Take $\psi^* \in S$ maximal for pointwise inclusion and an order $P^*$ with $(P^*, \psi^*)$ underlying $C$. A model dominating it would put a strictly larger member of $S$ above $\psi^*$; so $(P^*, \psi^*) \in \mathcal M(C)$.
4. Suppose $\psi \ne \psi'$ and put $\hat\psi(B) = \psi(B) \cup \psi'(B)$. A union of hereditary functions is hereditary, so $\hat\psi \in \bar\Psi$ by part 1; $(P, \hat\psi)$ underlies $C$, since $C(B) \in \psi(B)$ and $C(B)$ is $P$-above every other option of $\psi(B)$ and of $\psi'(B)$; and $P$ is an order. As $\psi \ne \psi'$, $\hat\psi$ strictly contains $\psi$ or $\psi'$ at some issue, so one of the two models is dominated by $(P, \hat\psi)$, a contradiction.
5. *$P_C$ is an order.* It is asymmetric and complete on distinct pairs; if $x \mathrel{P_C} y \mathrel{P_C} z$ with $x \ne z$, then $z \mathrel{P_C} x$ would close a cycle, so $x \mathrel{P_C} z$. By part 2, $(P_C, \psi)$ underlies $C$, so part 3 gives $\mathcal M(C) \ne \emptyset$. Now let $(P, \psi) \in \mathcal M(C)$.
    - Every binary issue is unconstrained: suppose $\psi(\{x, y\}) = \{x\}$ (so $C(\{x, y\}) = x$). Let $\psi'$ agree with $\psi$ except $\psi'(\{x, y\}) = \{x, y\}$. It is hereditary: a sub-issue of $\{x, y\}$ other than itself is a singleton, whose constraint is the singleton itself, and $\psi'(\tilde B) \cap \{x, y\} \subseteq \{x, y\}$ always. By part 2, $(P_C, \psi)$ underlies $C$, so $(P_C, \psi')$ does too (at $\{x, y\}$, $x \mathrel{P_C} y$). Then $(P_C, \psi')$, with $P_C$ an order, dominates $(P, \psi)$, a contradiction.
    - So for $x \ne y$, both options of $\{x, y\}$ are permissible, and $C(\{x, y\}) \mathrel{P}$ the other: $P_C \subseteq P$. Both are complete asymmetric relations on distinct pairs, so $P = P_C$.

Parts 1, 3, 4 and 2 are the source's Proposition 7 (i)–(ii), Proposition A.2, Proposition 4 and Proposition 5, and part 5 is its Proposition 3; part 5 obtains a minimum constraint model from acyclicity through part 2.

## Sources

- V. Cherepanov, T. Feddersen and A. Sandroni, "Rationalization", *Theoretical Economics* 8(3) (2013), 775–800, <https://doi.org/10.3982/TE970>, Section 5 (domination, the minimum constraint theory, acyclic choice functions, Propositions 3 and 4, pp. 782–784), Appendix A.1 (the relation $P_C$ and Proposition 5, p. 790), Proposition 7 (p. 791), Proposition A.2 (p. 793), and the proofs of Propositions 3, 4 and 5 (pp. 795–796).
