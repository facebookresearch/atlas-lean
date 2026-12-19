# Martens-Neven-Schwentick-Bex: expressiveness of XML Schema as single-type EDTDs

XML Schema, abstracted as single-type extended DTDs, can only reason about regular properties of the ancestors of a node: a homogeneous regular tree language is definable this way exactly when it is closed under ancestor-guarded subtree exchange.

**Theorem (Martens, Neven, Schwentick and Bex, 2006).** Trees are finite ordered unranked trees with labels from a finite alphabet $\Sigma$. An *extended DTD* (EDTD) is a tuple $D = (\Sigma, \Delta, d, s_d, \mu)$ where $\Delta$ is a finite set of types, $\mu : \Delta \to \Sigma$ assigns a label to each type, $s_d \in \Delta$ is the single start type, and $d$ assigns to each type $\tau$ a regular language $d(\tau) \subseteq \Delta^{*}$, its content model. A tree $t$ is valid for $D$ if $t = \mu(t')$ for a *witness* $t'$, a $\Delta$-labelled tree with root $s_d$ in which the sequence of labels of the children of every node labelled $\tau$ belongs to $d(\tau)$. The EDTD is *single-type* if for every type $\tau$ and every label $a \in \Sigma$, at most one type $\tau'$ with $\mu(\tau') = a$ occurs in the words of $d(\tau)$; that is, for all words $w, w' \in d(\tau)$ and all types $\tau_1$ occurring in $w$ and $\tau_2$ occurring in $w'$, $\mu(\tau_1) = \mu(\tau_2)$ implies $\tau_1 = \tau_2$, including the case $w = w'$. For a content model given by a regular expression in which every type occurring in the expression occurs in some word of its language, this is the condition that no two distinct types with the same label occur in the expression; it is separate from the one-unambiguity (unique particle attribution) requirement on content models. A tree language is *homogeneous* if all its trees have the same root label. For a node $v$ of $t$, $\mathrm{anc\text{-}str}_t(v)$ is the word of labels on the path from the root to $v$, both included, and $t_1[v_1 \leftarrow t_2]$ is $t_1$ with the subtree at $v_1$ replaced by $t_2$. A tree language $T$ is *closed under ancestor-guarded subtree exchange* if for all $t_1, t_2 \in T$ and nodes $v_1$ of $t_1$ and $v_2$ of $t_2$ with $\mathrm{anc\text{-}str}_{t_1}(v_1) = \mathrm{anc\text{-}str}_{t_2}(v_2)$, the tree $t_1[v_1 \leftarrow \mathrm{subtree}_{t_2}(v_2)]$ belongs to $T$. Then for every homogeneous regular tree language $T$, $T$ is definable by a single-type EDTD if and only if $T$ is closed under ancestor-guarded subtree exchange.

## Expansion

The theorem is the equivalence of conditions (a) and (c) of the source's Theorem 7.1. That theorem also proves both equivalent to definability by an EDTD with ancestor-based types, by an ancestor-based schema, and by ancestor-based patterns.

Single-type implies ancestor-based types (Proposition 6.3). Define $f$ on ancestor strings by $f(\mu(s_d)) = s_d$ and, for $f(w \cdot a) = \tau$ and a label $b$, let $f(w \cdot a \cdot b)$ be the unique type with label $b$ occurring in the words of $d(\tau)$. Every valid tree then has exactly one witness, which assigns $f(\mathrm{anc\text{-}str}_t(v))$ to each node $v$. Uniqueness needs the condition within a single word as well: if $d(\tau) = \{\tau_1 \tau_2\}$ with $\tau_1 \ne \tau_2$ and $\mu(\tau_1) = \mu(\tau_2)$, the two children have the same ancestor string but different types.

Ancestor-based types imply closure under the exchange (Proposition 6.5). Two nodes with equal ancestor strings receive the same type in the unique witnesses, so the witness subtree at $v_2$ can be grafted at $v_1$, giving a witness for the exchanged tree. The converse, from closure to a single-type EDTD (Theorem 7.1, (c) implies (a)), is the non-trivial direction. The source starts from any EDTD $D$ for $T$ with only useful types and takes as new types the nonempty sets $\mathrm{types}(w a) \subseteq \Delta$ of $D$-types that nodes with ancestor string $w a$ can receive in witnesses; there are finitely many, since they are subsets of $\Delta$. Closure under the exchange, together with the type-guarded exchange property of every EDTD, is what makes the resulting EDTD define $T$, and it is single-type because the new type of a node is a function of its ancestor string.

Key unstated prerequisites needed before this node is ready for formalization:

- Extended DTDs, witnesses and validity; homogeneous regular tree languages.
- The single-type condition on content languages, and its agreement with the syntactic condition on regular expressions without useless types.
- Ancestor strings, ancestor-based types and the uniqueness of witnesses for single-type EDTDs (Propositions 6.3 and 6.5).
- The type-guarded subtree exchange property of EDTDs and the construction of a single-type EDTD from the sets $\mathrm{types}(w a)$ for a language closed under ancestor-guarded subtree exchange (Theorem 7.1, (c) implies (a)).

## Depends on

- [Bottom-up finite tree automata](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)

## Proof depends on

- [Bottom-up finite tree automata](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)

## Sources

- W. Martens, F. Neven, T. Schwentick and G. J. Bex, "Expressiveness and complexity of XML Schema", *ACM Transactions on Database Systems* 31(3) (2006), 770–813, [doi:10.1145/1166074.1166076](https://doi.org/10.1145/1166074.1166076); numbering as in the authors' copy (Definition 2.3 for EDTDs and the homogeneity remark in §2.3; Definition 6.1 for single-type EDTDs in its syntactic regular-expression form; Definition 6.2 and Proposition 6.3 for ancestor-based types; Definition 6.4 and Proposition 6.5 for ancestor-guarded subtree exchange; Theorem 7.1 for the equivalence; Definition 3.1 for one-unambiguity, a separate restriction).
