# Satisfiability of quantifier-free separation logic with list segments and magic wand is undecidable

Quantifier-free separation logic with separating conjunction, separating implication (magic wand) and the list segment predicate has an undecidable satisfiability problem, and its valid formulas are not recursively enumerable. Dropping the magic wand gives PSPACE-complete fragments, even with a reachability predicate.

**Setting (Demri, Lozes and Mansutti).** Fix a countably infinite set of program variables and of locations. A *memory state* is a pair $(s, h)$ of a store $s$ mapping variables to locations and a heap $h$, a partial function from locations to locations with finite domain (one record field). Formulas of $\mathrm{SL}(\ast, -\!\!\ast, \mathtt{ls})$ are

$$
\pi ::= \mathtt{emp} \mid x = y \mid x \hookrightarrow y \mid \mathtt{ls}(x, y), \qquad \varphi ::= \pi \mid \neg\varphi \mid \varphi \wedge \varphi \mid \varphi \ast \varphi \mid \varphi \mathrel{-\!\!\ast} \varphi,
$$

with $(s, h) \models \mathtt{emp}$ iff $h$ is empty; $x = y$ iff $s(x) = s(y)$; $x \hookrightarrow y$ iff $s(x) \in \mathrm{dom}(h)$ and $h(s(x)) = s(y)$; $\mathtt{ls}(x, y)$ iff either $h$ is empty and $s(x) = s(y)$, or $h = \{\ell_0 \mapsto \ell_1, \dots, \ell_{n-1} \mapsto \ell_n\}$ for some $n \ge 1$ with pairwise distinct $\ell_0, \dots, \ell_n$, $\ell_0 = s(x)$ and $\ell_n = s(y)$; $\varphi_1 \ast \varphi_2$ iff $h$ splits into disjoint $h_1 + h_2$ with $(s, h_i) \models \varphi_i$; and $\varphi_1 \mathrel{-\!\!\ast} \varphi_2$ iff for every heap $h'$ disjoint from $h$ with $(s, h') \models \varphi_1$, $(s, h + h') \models \varphi_2$. A formula is *satisfiable* if some memory state satisfies it.

**Theorem (Demri, Lozes and Mansutti).** The satisfiability problem for $\mathrm{SL}(\ast, -\!\!\ast, \mathtt{ls})$ is undecidable, and the set of valid $\mathrm{SL}(\ast, -\!\!\ast, \mathtt{ls})$ formulas is not recursively enumerable.

The paper also notes that the set of satisfiable formulas is not recursively enumerable either, and derives undecidability for $\mathrm{SL}(\ast, -\!\!\ast)$ extended with atoms expressing $\mathtt{reach}(x, y) = 2$ and $\mathtt{reach}(x, y) = 3$. In contrast, it shows that $\mathrm{SL}(\ast, \mathtt{reach}^+)$ and variants are PSPACE-complete.

## Depends on

- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Separating implication](../../safe-backward-rules-for-heap-imp/separating-implication-and-safe-backward-precond/wand.md)

## Proof depends on


- [Heap predecessor predicate](heap-location-has-predecessor.md)
- [Equality of heap successors](heap-successor-equality.md)
- [Points-to between heap successors](heap-successor-points-to.md)
- [Encoding a store by reserved heap cells](store-encoding-by-heap-cells.md)

## Expansion

The store encoding represents variable values by the contents of reserved heap cells. The three auxiliary predicates specify the heap tests for predecessor existence, equality of successors, and points-to between successors.

The proof requires the effective translations from first-order one-field separation logic with magic wand into quantifier-free separation logic with list segments and magic wand, and the correctness equivalences for satisfiability and validity. In particular, it requires the clauses that implement quantification by adding a single reserved cell and that use auxiliary copies of variables to carry store values across the disjoint heaps of a magic wand (Demri, Lozes and Mansutti, Section 3.3). It also requires the formulas and equivalence proofs expressing all three auxiliary predicates using list segments and the separating connectives, with the hypotheses under which those equivalences apply in the translation (Section 3.4). The semantic definitions of the predicates do not establish those equivalences.

The two source-logic prerequisites are the undecidability of satisfiability and the non-recursive-enumerability of validity for closed formulas of first-order separation logic with one record field and magic wand. Proposition 3.1 of Demri, Lozes and Mansutti attributes these results to earlier work by Brochenin, Demri and Lozes and by Demri and Deters; both prerequisites require links to results backed by their primary proofs.

## Sources

- Stéphane Demri, Étienne Lozes and Alessio Mansutti, "The Effects of Adding Reachability Predicates in Quantifier-Free Separation Logic", ACM Transactions on Computational Logic 22(2):1–56, 2021, <https://doi.org/10.1145/3448269>; read in arXiv:1810.05410v2, <https://arxiv.org/abs/1810.05410v2>: Section 2.1 (syntax and semantics), Proposition 3.1, Theorems 3.12 (undecidability) and 3.13 (validities not r.e.) with the remarks that follow them, Corollary 3.15 ($\mathtt{reach}(x, y) = 2$ and $= 3$) and Corollary 3.16 (further undecidable variants) in Section 3.5, in the numbering of that version.
- Rémi Brochenin, Stéphane Demri and Étienne Lozes, "On the almighty wand", Information and Computation 211, pp. 106–137, 2012, <https://doi.org/10.1016/j.ic.2011.12.003>; undecidability of $\mathrm{SL}(\forall, -\!\!\ast)$; cited for attribution, the result as read in Section 3 of the paper by Stéphane Demri, Étienne Lozes and Alessio Mansutti above (arXiv:1810.05410v2).
