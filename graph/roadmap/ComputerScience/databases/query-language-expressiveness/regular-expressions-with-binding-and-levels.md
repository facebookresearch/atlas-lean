# Regular expressions with binding and nesting levels

Regular expressions with binding (REWBs) describe languages of data words, words whose letters carry data values: a letter can bind its data value to a variable, and later letters can compare their values with it. The levels $F_i$ sort REWBs syntactically by how deeply bindings and Kleene stars nest inside each other.

**Expressions (Praveen and Srivathsan, Definition 2.1, after Libkin, Tan and Vrgoč).** Fix a set $\Sigma$ of letters; no finiteness is assumed. Variables are natural numbers. The conditions are built from the atoms $x^{=}$ and $x^{\ne}$, for variables $x$, with $\neg$, $\wedge$ and $\vee$. The REWBs over $\Sigma$ are the terms

$$
r ::= \varepsilon \mid a \mid a[c] \mid r + r \mid r \cdot r \mid r^\ast \mid a{\downarrow}_x(r)
$$

with $a \in \Sigma$, $c$ a condition and $x$ a variable. Read informally, $a[c]$ is a letter $a$ whose data value satisfies $c$, and $a{\downarrow}_x(r)$ reads a letter $a$, binds its data value to $x$ and continues with $r$, the scope of the binding. Each expression uses finitely many variables, with no bound common to all expressions.

**Levels (Section 3 of the source).** The sets $F_0$, $E_1$, $F_1$, $E_2$, $F_2$, $\dots$ of expressions are defined by induction on $i \ge 1$ by

$$
F_0 ::= \varepsilon \mid a \mid a[c] \mid F_0 + F_0 \mid F_0 \cdot F_0 \mid F_0^\ast, \qquad E_i ::= F_{i-1} \mid E_i + E_i \mid E_i \cdot E_i \mid a{\downarrow}_{x}(E_i), \qquad F_i ::= E_i \mid F_i + F_i \mid F_i \cdot F_i \mid F_i^\ast,
$$

with $a \in \Sigma$, $c$ any condition and $x$ any variable. So $F_0$ is the smallest set that contains $\varepsilon$, every $a$ and every $a[c]$ and is closed under $+$, $\cdot$ and ${}^\ast$; its guards $a[c]$ may test any variables. For $i \ge 1$, $E_i$ is the smallest set that contains $F_{i-1}$ and is closed under $+$, $\cdot$ and every binding $a{\downarrow}_x(\cdot)$, and $F_i$ is the smallest set that contains $E_i$ and is closed under $+$, $\cdot$ and ${}^\ast$. There is no level $E_0$.

## Remarks

The source's claims beyond the statement above. Praveen and Srivathsan read $F_i$ as the expressions in which iterated bindings, bindings under a star, nest to depth $i$ (Section 3, p. 4, numbering of arXiv:1603.00658v2). Since the grammar puts $F_{i-1}$ inside $E_i$ and $E_i$ inside $F_i$, each level $F_i$ is contained in the next ([F-levels are nested](mono-f.md)), and the source notes that the union of all levels is the set of all REWBs, so every REWB lies in some $F_i$ ([Every REWB lies in a finite level](exists-level.md)) (Section 3, p. 4, numbering of arXiv:1603.00658v2). The remaining claims concern the [data language](language-of-a-regular-expression-with-binding.md) $L(r)$ of an expression $r$, as the source's Definition 2.2 defines it (p. 3, numbering of arXiv:1603.00658v2). Praveen and Srivathsan construct expressions $(r_i)_{i \ge 1}$ with each $r_i$ in $F_i$ and no expression in $F_{i-1}$ defining the same language. For convenience they use unboundedly many letters of the finite alphabet and unboundedly many variables, and they note that a constant number of each suffices (Section 3, p. 117:5). Their Definition 3.1 takes the alphabet $\{a_1, b_1, a_2, b_2, \dots\}$, $r_1 = (a_1{\downarrow}_{x_1}(b_1[x_1^{=}]))^\ast$ and $r_i = (a_i{\downarrow}_{x_i}(r_{i-1}\, b_i[x_i^{=}]))^\ast$ for $i \ge 2$, and their Theorem 3.3 states that for every $i$ no expression in $E_i$ defines $L(r_i)$ (pp. 117:5–117:6, numbering of the ICALP 2016 version). This is [Strict language separation for iterated bindings](witness-language-separation.md).

## Sources

- M. Praveen and B. Srivathsan, "Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity", 43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016), Leibniz International Proceedings in Informatics (LIPIcs) 55, pp. 117:1–117:14, 2016, <https://doi.org/10.4230/LIPIcs.ICALP.2016.117>. Read in arXiv:1603.00658v2, <https://arxiv.org/abs/1603.00658v2>; Definitions 2.1 and 2.2 (REWBs and their semantics, p. 3), the grammar of the levels in Section 3 (p. 4), Definition 3.1 and Theorem 3.3 (pp. 4–5), numbering of arXiv:1603.00658v2. The Remarks were read in the ICALP 2016 version, [publisher's copy](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.117/LIPIcs.ICALP.2016.117.pdf): Section 3, Definition 3.1 and Theorem 3.3 (pp. 117:5–117:6), numbering of that version.
- Leonid Libkin, Tony Tan and Domagoj Vrgoč, "Regular Expressions with Binding over Data Words for Querying Graph Databases", Developments in Language Theory (DLT 2013), Lecture Notes in Computer Science 7907, pp. 325–337, Springer, 2013, <https://doi.org/10.1007/978-3-642-38771-5_29> (not read; unverified). The first source credits it with the introduction of REWBs.
