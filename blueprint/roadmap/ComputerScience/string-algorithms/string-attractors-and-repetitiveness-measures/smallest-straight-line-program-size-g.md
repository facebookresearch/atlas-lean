# Smallest straight-line program size $g$

This page fixes the grammar-based repetitiveness measure of a string. The measure asks how small a context-free grammar that generates exactly that one string can be, with grammars taken in the form of straight-line programs.

**Definition.** Let $T$ be a string over a finite alphabet. A *straight-line program* (SLP) for $T$ is a context-free grammar with a start symbol and exactly one rule per nonterminal, each of the form $X \to a$ for a letter $a$ or $X \to Y Z$ for nonterminals $Y, Z$, whose nonterminals can be ordered so that every right-hand side uses only nonterminals earlier than its left-hand side; such a grammar generates exactly one string, and it is an SLP for $T$ if that string is $T$. $g(T)$ denotes the size (number of rules) of a smallest SLP for $T$.

Navarro measures $g$ instead as the total right-hand-side length of a smallest grammar generating only $T$; the two agree up to a constant factor.

## Sources

- Gonzalo Navarro, "Indexing Highly Repetitive String Collections, Part I: Repetitiveness Measures", ACM Computing Surveys 54(2) (2021), arXiv:2004.02781 — Section 3, grammar compression (definition of the measure $g$).
