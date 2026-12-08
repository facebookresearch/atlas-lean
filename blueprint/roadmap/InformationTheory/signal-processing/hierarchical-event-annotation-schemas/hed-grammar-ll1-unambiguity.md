# LL(1) unambiguity and linear-time parsing of the HED grammar

The factored HED tag-string grammar satisfies the $\mathrm{LL}(1)$ disjointness conditions on every nonterminal, guaranteeing that every syntactically valid HED annotation has a unique abstract syntax tree computable in deterministic linear time.

**Theorem.** The context-free grammar $G_{\mathrm{HED}}$ over $\Sigma_{\mathrm{tok}} = \{\mathtt{(}, \mathtt{)}, \mathtt{,}, \mathsf{TAG}\}$ is $\mathrm{LL}(1)$. Consequently:

1. **Unambiguity:** Every token string $w \in L(G_{\mathrm{HED}})$ admits a **unique** leftmost derivation and hence a unique abstract HED event tree $\operatorname{parse}(w) \in \mathcal{T}_{\mathrm{HED}}$.

2. **Linear-time deterministic parsing:** Membership $w \in L(G_{\mathrm{HED}})$ and construction of $\operatorname{parse}(w)$ are decidable in $O(|w|)$ time by a deterministic predictive parser; implementing the right-recursive list production $E'$ iteratively as a loop (or with tail-call elimination) uses $O(d_{\mathrm{paren}}(w) + 1)$ auxiliary stack space, where $d_{\mathrm{paren}}(w)$ is the maximum parenthesis nesting depth of $w$ (whereas naive non-tail-recursive descent on $E'$ uses $O(|w|)$ stack space).

**Proof sketch.** This is an elementary application of the $\mathrm{LL}(1)$ unambiguity theorem (Aho–Lam–Sethi–Ullman 2006, Section 4.4.3) to $G_{\mathrm{HED}}$. With end-of-input marker $\bot$:

- $\operatorname{FIRST}(I) = \operatorname{FIRST}(E) = \operatorname{FIRST}(S) = \{\mathsf{TAG}, \mathtt{(}\}$, and the two alternatives of $I$ begin with disjoint terminals $\mathsf{TAG}$ and $\mathtt{(}$;
- $\operatorname{FIRST}(E') = \{\mathtt{,}, \varepsilon\}$ and $\operatorname{FOLLOW}(E') = \{\mathtt{)}, \bot\}$, so $\operatorname{FIRST}(\mathtt{,}\,I\,E') = \{\mathtt{,}\}$ is disjoint from $\operatorname{FOLLOW}(E')$.

Every nonterminal thus has disjoint one-token prediction sets, establishing $\mathrm{LL}(1)$ unambiguity and $O(|w|)$ predictive parsing.

## Depends on

- [Formal context-free grammar for parenthesized HED tag strings](hed-tag-string-grammar.md)

## Proof depends on

- [Formal context-free grammar for parenthesized HED tag strings](hed-tag-string-grammar.md)

## Sources

- A. V. Aho, M. S. Lam, R. Sethi and J. D. Ullman, *Compilers: Principles, Techniques, and Tools*, 2nd ed., Addison-Wesley, 2006, Section 4.4.3 (LL(1) grammars and unambiguity).
- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`), Sections 3.2.7.1 and 3.2.7.3 (parenthesis and empty-group syntax rules), [03_HED_formats.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/03_HED_formats.md).
