# Language of an extended regular expression

Fix a finite alphabet $\Sigma$ with at least two letters and a countably infinite set of variable symbols disjoint from the letters and metacharacters. Extended regular expressions are finite syntax trees built from letters, the empty-word expression $\varepsilon$, the empty-language expression $\emptyset$, concatenation, disjunction, Kleene star, bindings $x\{\beta\}$, and references $\&x$. The body $\beta$ of a binding for $x$ may contain neither a binding for $x$ nor a reference to $x$. Write $\Sigma^*$ for the finite words over $\Sigma$, including the empty word, and $\Sigma^+$ for the nonempty ones.

A parse is a finite ordered rooted tree whose nodes are labeled by an expression and its matched word. A letter and $\varepsilon$ are leaves matching the corresponding one-letter word and the empty word, respectively; $\emptyset$ cannot label a parse node. A disjunction has one child for the chosen operand and takes its word. A concatenation has two children for its operands in order and takes the concatenation of their words. A Kleene star either is a leaf matching the empty word or has $k\ge 1$ ordered children for its operand, each matching a word in $\Sigma^+$; in the latter case its word is the concatenation of the children's words in order. A binding has one child for its body and takes its word. A reference to $x$ is a leaf whose word is that of the last preceding binding node for $x$ in left-to-right depth-first postorder, which visits each node after its children; if there is no such binding node, the reference matches the empty word.

The language $L(\gamma)$ of an extended regular expression $\gamma$ consists of the words in $\Sigma^*$ that occur as the matched word at the root of a parse whose root expression is $\gamma$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Dominik D. Freydenberger and Mario Holldack, "Document Spanners: From Expressive Power to Decision Problems", 19th International Conference on Database Theory (ICDT 2016), doi:10.4230/LIPIcs.ICDT.2016.17, Section 2.1, Definitions 1–3, pp. 17:3–17:4.
