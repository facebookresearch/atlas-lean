# Fagin-Kimelfeld-Reiss-Vansummeren: regular spanners equal variable-set automata

Document spanners map strings to relations over their spans; variable-set automata capture exactly the regular spanners, regex formulas capture exactly the hierarchical ones, and string-equality selection gives the strictly more expressive core spanners over alphabets with two letters.

**Theorem (Fagin, Kimelfeld, Reiss and Vansummeren, 2015).** Fix a finite alphabet $\Sigma$. A *span* of a string $s$ is an interval $[i, j\rangle$ of positions with $1 \le i \le j \le \lvert s \rvert + 1$, and a *spanner* with variables $V$ maps each string $s$ to a finite set of assignments of spans of $s$ to $V$. *Regex formulas* are regular expressions extended with capture expressions $x\{\gamma\}$, and *variable-set automata* (vset-automata) are finite automata whose transitions read a letter, or open ($x \vdash$) or close ($\dashv x$) a variable; a run defines an assignment when every variable is opened exactly once and closed exactly once afterwards. A spanner is *hierarchical* if, in every output assignment, any two spans are either disjoint or one contains the other.

1. The spanners definable by vset-automata are exactly the *regular spanners*: the closure of the spanners definable by regex formulas under union, projection and natural join.
2. The spanners definable by regex formulas are exactly the hierarchical regular spanners; in particular regex formulas are strictly less expressive than vset-automata, since a vset-automaton running the operations $x \vdash, y \vdash, \dashv x, \dashv y$ in this order produces crossing spans.
3. If $\lvert \Sigma \rvert \ge 2$, *core spanners*, the closure of regex formulas under union, projection, natural join and string-equality selection $\zeta^{=}_{x,y}$ (which keeps the assignments whose spans for $x$ and $y$ carry equal substrings), are strictly more expressive than regular spanners.

## Expansion

Item 1 is proved by automata constructions: union and projection are direct, natural join is a product construction synchronizing the variable operations, and conversely a vset-automaton is decomposed, by a state-elimination argument over the possible orders of variable operations, into a union of joins of regex formulas. For item 2, a regex formula nests its capture expressions as a parse tree, so its spans are disjoint or nested; conversely a hierarchical regular spanner admits automata whose variable operations are well nested, which translate back into capture syntax. For item 3, a Boolean regular spanner defines a regular language, whereas the core spanner $\pi_{\emptyset}\, \zeta^{=}_{x,y}\, (x\{\Sigma^*\} \cdot y\{\Sigma^*\})$ is true exactly on the squares $w w$, a non-regular language when $\lvert \Sigma \rvert \ge 2$ by the pumping lemma applied to $a^n b a^n b$; over a unary alphabet this argument does not apply, which is why the hypothesis is needed.

Key unstated prerequisites needed before this node is ready for formalization:

- Spans, spanners, regex formulas with capture expressions and variable-set automata with valid runs.
- Automata constructions for union, projection and natural join of spanners, and hierarchical spanners.
- String-equality selection and the non-regularity of the language of squares over a two-letter alphabet.

## Depends on

- [Core spanners](../query-language-expressiveness/document-spanners/core-spanners.md)

## Proof depends on

- [Core spanners](../query-language-expressiveness/document-spanners/core-spanners.md)

## Sources

- R. Fagin, B. Kimelfeld, F. Reiss and S. Vansummeren, "Document spanners: a formal approach to information extraction", Journal of the ACM 62(2) (2015), Article 12, [doi:10.1145/2699442](https://doi.org/10.1145/2699442) (the expressiveness theorems for regex formulas, vset-automata and regular spanners, and the core simplification lemma).
