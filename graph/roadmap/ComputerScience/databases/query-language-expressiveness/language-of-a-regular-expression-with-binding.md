# Language of a regular expression with binding

Fix a set $\Sigma$ of letters and a set $D$ of data values; no assumption is made on their size. A data word is a finite sequence $(a_1, d_1) \cdots (a_n, d_n)$ of pairs with $a_i \in \Sigma$ and $d_i \in D$, and a data language is a set of data words. Let $r$ be a [regular expression with binding](regular-expressions-with-binding-and-levels.md) over $\Sigma$; its variables are natural numbers.

**Valuations.** A valuation is a partial map $\nu$ from the variables to $D$. A data value $d$ and a valuation $\nu$ satisfy $x^{=}$ when $\nu(x)$ is defined and equals $d$, and $x^{\ne}$ otherwise, so also when $\nu(x)$ is undefined; $\neg$, $\wedge$ and $\vee$ are read classically. The free variables of an expression are given by $\mathrm{fv}(\varepsilon) = \mathrm{fv}(a) = \emptyset$, $\mathrm{fv}(a[c])$ the set of variables occurring in $c$, $\mathrm{fv}(s + t) = \mathrm{fv}(s \cdot t) = \mathrm{fv}(s) \cup \mathrm{fv}(t)$, $\mathrm{fv}(s^\ast) = \mathrm{fv}(s)$ and $\mathrm{fv}(a{\downarrow}_x(s)) = \mathrm{fv}(s) \setminus \{x\}$. A valuation is compatible with $r$ when it is defined on every free variable of $r$.

**Language under a valuation.** For every valuation $\nu$, compatible or not, the data language $L(r, \nu)$ is defined by induction on $r$:

$$
L(\varepsilon, \nu) = \{\varepsilon\}, \qquad L(a, \nu) = \{(a, d) \mid d \in D\}, \qquad L(a[c], \nu) = \{(a, d) \mid d \in D,\ d, \nu \models c\},
$$

$L(s + t, \nu) = L(s, \nu) \cup L(t, \nu)$, $L(s \cdot t, \nu) = L(s, \nu) \cdot L(t, \nu)$ (the concatenations $uv$ of a word of the first with a word of the second), $L(s^\ast, \nu) = L(s, \nu)^\ast$ (the concatenations of finitely many words of $L(s, \nu)$, the empty word included), and

$$
L(a{\downarrow}_x(s), \nu) = \bigcup_{d \in D} \{(a, d)\} \cdot L(s, \nu[x \mapsto d]),
$$

where $\nu[x \mapsto d]$ maps $x$ to $d$ and agrees with $\nu$ elsewhere. The same valuation $\nu$ is used on both sides of a sum or a concatenation and on every factor of a star.

**Language.** The data language of $r$ is

$$
L(r) = \bigcup_{\nu \text{ compatible with } r} L(r, \nu),
$$

so a data word lies in $L(r)$ when a single compatible valuation, chosen once for the whole word, puts it in $L(r, \nu)$.

## Remarks

The source's claims beyond the statement above. Praveen and Srivathsan work over a finite alphabet and a countably infinite set of data values (Section 2.1, p. 2), and define $L(r, \nu)$ only for compatible valuations (Definition 2.2, p. 3). Their example after Definition 2.2 is $a{\downarrow}_x(b[x^{=}]^\ast)$, whose language consists of the data words $a b^n$, $n \ge 0$, whose positions all carry the same data value (p. 3). Page numbers are those of arXiv:1603.00658v2.

## Sources

- M. Praveen and B. Srivathsan, "Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity", 43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016), Leibniz International Proceedings in Informatics (LIPIcs) 55, pp. 117:1–117:14, 2016, <https://doi.org/10.4230/LIPIcs.ICALP.2016.117>. Read in arXiv:1603.00658v2, <https://arxiv.org/abs/1603.00658v2>; Section 2.1 (data words, p. 2; satisfaction of conditions, p. 3), Definition 2.2 (semantics) and the example after it (p. 3), numbering of arXiv:1603.00658v2.
