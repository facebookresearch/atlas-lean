# Non-context-free parsing expression languages

This page compares the languages that parsing expression grammars recognize with the context-free languages. It asks whether some parsing expression language lies outside the context-free class, and it uses the language of strings $a^n b^n c^n$ as a witness.

A [parsing expression grammar](parsing-expression-grammars.md) $G$ has a set $V_T$ of terminals, a set of nonterminals, rules $A \leftarrow e$ and a start expression $e_S$. $L(G)$, the language $G$ recognizes, is the set of input strings over $V_T$ on which $e_S$ succeeds. A parsing expression language is a language $L(G)$ for some such $G$. A language is context-free if a context-free grammar generates it. Here the terminals are $a$, $b$ and $c$, and $x^n$ means $n$ copies of $x$. For expressions $e$ and $e'$:

- $e\,e'$ is the sequence: it runs $e$, then runs $e'$ on the rest of the input.
- $e / e'$ is ordered choice: it tries $e$, and tries $e'$ only if $e$ fails.
- $\&e$ succeeds, consuming no input, when $e$ succeeds, and fails otherwise.
- $!e$ succeeds, consuming no input, when $e$ fails, and fails otherwise.
- $\varepsilon$ is the empty expression, which succeeds and consumes nothing.
- $a^*$ consumes as many consecutive $a$'s as possible, possibly none.
- $.$ consumes any one terminal, so $!.$ succeeds exactly at the end of the input.

**Theorem.** The class of parsing expression languages includes languages that are not context-free. The grammar with rules $A \leftarrow a A b / \varepsilon$, $B \leftarrow b B c / \varepsilon$, $D \leftarrow \&(A\,!(a / b))\;a^*\,B\;!.$ and start expression $D$ recognizes $\{a^n b^n c^n \mid n \ge 0\}$.

The predicate accepts exactly the inputs that begin with $a^n b^n$ followed by neither $a$ nor $b$. The rest of $D$, $a^* B\,!.$, then requires the remaining input to be $b^n c^n$ followed by the end of the input.

## Depends on

- [Parsing expression grammars](parsing-expression-grammars.md)

## Proof depends on

- [The language $a^n b^n c^n$ is not context-free](../../../../TheoryOfComputation/context-free-languages/closure-and-pumping/non-closure-of-context-free-languages/anbncn-lang-not-is-context-free.md)

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>, Section 3.4: the theorem that the parsing expression languages include non-context-free languages, with a grammar for $a^n b^n c^n$.
