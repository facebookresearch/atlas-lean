# First-order arithmetic as an assertion language

The assertion language $\mathcal{N}$ is first-order logic with equality over the signature with the constants $0$ and $1$,
the binary function symbols $+$ and $\cdot$, and the binary predicate symbol $<$; its variables are indexed by the natural
numbers. A store $s$ assigns an arbitrary integer $s(x)$ to each variable $x$. A formula $\varphi$ of $\mathcal{N}$ *holds* in $s$
when $\varphi$ is true in the standard model $\mathbb{Z}$, which interprets $0$, $1$, $+$, $\cdot$ and $<$ as integer zero, one,
addition, multiplication and strict order and $=$ as equality, with each free variable $x$ of $\varphi$ assigned the value
$s(x)$. Quantified variables range over all integers.

## Remarks

The source's claims beyond the statement above.

- "For concreteness we could take $\mathcal{L}_1 = \mathcal{N}$ where nonlogical symbols in $\mathcal{N}$ are
  $\{<, =, +, \cdot, 0, 1\}$" (Cook, §2, p. 71).
- "A Boolean expression is any quantifier-free formula of $\mathcal{L}_1$." and "Numerical expressions are terms of
  $\mathcal{L}_1$." (Cook, §2, "Expressions", p. 71).
- "If $E$ is a term or formula, $t_1, \dots, t_k$ are terms, and $y_1, \dots, y_k$ are distinct variables, then
  $E^{t_1 \cdots t_k}_{y_1 \cdots y_k}$ indicates the result of simultaneously substituting $t_1, \dots, t_k$ for free
  occurrences of $y_1, \dots, y_k$, respectively, in $E$." (Cook, §3, "Notation", p. 72)

## Sources

- S. A. Cook, "Soundness and completeness of an axiom system for program verification", *SIAM Journal on Computing* 7(1):70–90, 1978, <http://www.cs.utoronto.ca/~sacook/homepage/soundness.pdf>: Section 2 (the predicate-calculus language and the example language with symbols $<, =, +, \cdot, 0, 1$), Section 3 (the interpretation of that language in the integers) and the substitution notation.
