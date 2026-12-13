# A preference order is identifiable exactly when it belongs to a minimum constraint model

*Setting.* Choice functions, preferences, orders, models underlying a choice function $C$, $\bar\Psi$ (the hereditary constraint functions), domination, the minimum constraint theory $\mathcal M(C)$ and the relation $P_C$ are as on [the minimum constraint page](minimum-constraint-rationalization.md). *Permissibility assumptions* are a finite set $\mathcal A$ of pairs $(y, B)$ with $B$ an issue and $y \in B$; $\Psi_{\mathcal A}$ is the set of $\psi \in \bar\Psi$ with $y \in \psi(B)$ for every $(y, B) \in \mathcal A$. The theory of order $\mathcal A$-rationalization *identifies* an order $\dot P$ if some model $(P, \psi)$ with $P$ an order and $\psi \in \Psi_{\mathcal A}$ underlies $C$, and every such model has $P = \dot P$. An order $\dot P$ is *identifiable* if some $\mathcal A$ makes the theory of order $\mathcal A$-rationalization identify it. Under the theory of $\mathcal A$-rationalization (preferences not required to be orders), $x$ is *revealed to be preferred* to $y$ if some model $(P, \psi)$ with $\psi \in \Psi_{\mathcal A}$ underlies $C$ and every such model has $x \mathrel{P} y$.

**Theorem.** Let $C$ be a choice function.

1. An order $P$ is identifiable if and only if $(P, \psi) \in \mathcal M(C)$ for some constraint function $\psi$.
2. For any permissibility assumptions $\mathcal A$, if $C(\{x, y\}) = x$ with $x \ne y$, then $y$ is not revealed to be preferred to $x$ under the theory of $\mathcal A$-rationalization.

## Depends on

- [Minimum constraint rationalization identifies binary-choice preferences and constraints](minimum-constraint-rationalization.md)

## Proof depends on

- [Minimum constraint rationalization identifies binary-choice preferences and constraints](minimum-constraint-rationalization.md)

Proof.

1. *Only if.* Let the theory of order $\mathcal A$-rationalization identify $P$. The set of $\psi \in \Psi_{\mathcal A}$ with $(P, \psi)$ underlying $C$ is nonempty and finite; take $\bar\psi$ maximal in it for pointwise inclusion. Suppose $(P, \bar\psi)$ is dominated by a model $(P', \psi')$ with $P'$ an order and $\psi' \in \bar\Psi$. Then $\psi' \supseteq \bar\psi$, so $\psi' \in \Psi_{\mathcal A}$; maximality of $\bar\psi$ gives $P' \ne P$. But $(P', \bar\psi)$ underlies $C$ (as $C(B) \in \bar\psi(B)$ and $C(B)$ is $P'$-above every other option of $\psi'(B) \supseteq \bar\psi(B)$), and $\bar\psi \in \Psi_{\mathcal A}$, contradicting identification. So $(P, \bar\psi) \in \mathcal M(C)$.
2. *If.* Let $(P, \psi) \in \mathcal M(C)$ and $\mathcal A = \{(y, B) : y \in \psi(B)\}$, so $\Psi_{\mathcal A}$ consists of the hereditary $\psi' \supseteq \psi$. $(P, \psi)$ itself is a model of the theory of order $\mathcal A$-rationalization underlying $C$. Suppose $(P', \psi')$ is another, with $P' \ne P$. Since $\psi' \supseteq \psi$ and $(P, \psi)$ is not dominated, $\psi' = \psi$; so $(P', \psi)$ underlies $C$. Choose $a, b$ with $a \mathrel{P} b$ and $b \mathrel{P'} a$, and let $\hat\psi$ agree with $\psi$ except $\hat\psi(\{a, b\}) = \{a, b\}$; it is hereditary (the proper sub-issues of $\{a, b\}$ are singletons) and contains $\psi$.
    - If $b \notin \psi(\{a, b\})$, then $\psi(\{a, b\}) = \{a\}$, $C(\{a, b\}) = a$, and $(P, \hat\psi)$ underlies $C$ since $a \mathrel{P} b$; it dominates $(P, \psi)$, a contradiction.
    - If $b \in \psi(\{a, b\})$, then $C(\{a, b\}) = b$ because $(P', \psi)$ underlies $C$ and $b \mathrel{P'} a$; and $a \notin \psi(\{a, b\})$, since otherwise $(P, \psi)$ would need $b \mathrel{P} a$. So $(P', \hat\psi)$ underlies $C$ and dominates $(P, \psi)$, a contradiction.

    So every such model has preference $P$: $P$ is identified.

3. *Part 2.* If no model $(P, \psi)$ with $\psi \in \Psi_{\mathcal A}$ underlies $C$, nothing is revealed. Otherwise, by part 2 of the minimum constraint page, $(P_C, \psi)$ underlies $C$, with $\psi \in \Psi_{\mathcal A}$ and $P_C$ a preference; and $x \mathrel{P_C} y$, so $y \mathrel{P_C} x$ fails.

Part 1 follows the source's proof of Theorem 1 and part 2 is its Corollary 1, which it derives from Proposition 5 (part 2 of the minimum constraint page) in the same way.

## Sources

- V. Cherepanov, T. Feddersen and A. Sandroni, "Rationalization", *Theoretical Economics* 8(3) (2013), 775–800, <https://doi.org/10.3982/TE970>, Section 5 (permissibility assumptions, $\Psi_{\mathcal A}$, Definition 2 of identification and identifiability, Theorem 1, pp. 782–783), Appendix A.1 (Corollary 1, p. 790), and the proof of Theorem 1, p. 795.
