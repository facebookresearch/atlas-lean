# Empirical content of rationalization theory

Let $A$ be a finite set of alternatives and $\mathcal B$ the set of its nonempty subsets (issues). A *choice function* is a map $C : \mathcal B \to A$ with $C(B) \in B$. A *preference* is an asymmetric binary relation on $A$; an *order* is a complete transitive preference. A *psychological constraint function* is a map $\psi : \mathcal B \to \mathcal B$ with $\emptyset \ne \psi(B) \subseteq B$. A pair $(P, \psi)$ *underlies* $C$ if for every issue $B$, $C(B) \in \psi(B)$ and $C(B) \mathrel{P} y$ for every $y \in \psi(B)$ with $y \ne C(B)$. A *rationale* is any binary relation $R$ on $A$; it *rationalizes* $x \in B$ if $x \mathrel{R} y$ for every $y \in B$ with $y \ne x$. A finite set $\mathcal R$ of rationales defines $\psi_{\mathcal R}(B)$, the set of $x \in B$ rationalized in $B$ by some member of $\mathcal R$. $C$ is *consistent with basic rationalization theory* if some pair $(P, \psi_{\mathcal R})$ with $P$ a preference underlies it, and *consistent with order rationalization theory* if some such pair with $P$ an order underlies it.

$C$ satisfies *Weak WARP* if for all $x \ne y$ and $\{x, y\} \subseteq B_1 \subseteq B_2$, $C(\{x, y\}) = C(B_2) = x$ implies $C(B_1) \ne y$. Choices $C(B)$ and $C(B^*)$ are *anomalous* if $B \subseteq B^*$, $C(B) \ne C(B^*)$ and $C(B^*) \in B$; write $x \mathrel{\mathrm{Rev}} y$ if $x = C(B)$ and $y = C(B^*)$ for some anomalous pair. $C$ satisfies *No Binary Chain Cycles* if there is no chain $x_0, \dots, x_n$ with $x_0 = x_n$ and $x_i \mathrel{\mathrm{Rev}} x_{i+1}$ for $i = 0, \dots, n-1$.

**Theorem.** A choice function is consistent with basic rationalization theory if and only if it satisfies Weak WARP. It is consistent with order rationalization theory if and only if it satisfies No Binary Chain Cycles.

## Depends on

None.

## Proof depends on

- [Exists topological order](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/dag-supported-coefficient-matrices-of-linear-str/exists-topological-order.md)

## Sources

- V. Cherepanov, T. Feddersen and A. Sandroni, "Rationalization", *Theoretical Economics* 8(3) (2013), 775–800, <https://doi.org/10.3982/TE970>, Section 3 (basic concepts: issues, choice functions, preferences and orders, psychological constraint functions, models underlying a choice function, rationales, $\psi_{\mathcal R}$, the basic and order rationalization theories), Section 4 (Weak WARP, anomalous choices, Rev, No Binary Chain Cycles, Proposition 1). The appendix proof (Proposition 7, Lemma 1, Propositions A.1 and A.5 with no permissibility assumptions, read in full) builds rationales from the constraint function, shows that a model underlies $C$ only if its preference contains the relation $x \mathrel{P_C} y$ ("$x = C(B)$, $y = C(B^*)$ for an anomalous pair"), and conversely uses $P_C$ (asymmetric under Weak WARP) or, for orders, a linear extension of the acyclic $P_C$ obtained by topological ordering of the finite set of alternatives.
