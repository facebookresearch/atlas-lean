# Characteristic property of partial derivatives

For a regular expression $r$ over an
alphabet with decidable equality and a letter $a$, the left quotient
$a^{-1}L(r) = \{x : ax \in L(r)\}$ of the language of $r$ is the union of the languages of the
partial derivatives of $r$ with respect to $a$:
$a^{-1}L(r) = \bigcup_{s \in \mathrm{pder}_a r} L(s)$.

## Sources

- T. Nipkow and D. Traytel, "Unified decision procedures for regular expression equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558, Springer, 2014, Section 4.2 (the characteristic property of partial derivatives), crediting V. Antimirov, "Partial derivatives of regular expressions and finite automaton constructions", Theoretical Computer Science 155 (1996).
