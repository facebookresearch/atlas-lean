# The ∀∀∀∃* consequences of the combined additive and multiplicative theory of the reals are r.e.-complete

The union of the complete theories of the real numbers as an additive structure and as a multiplicative structure, each with scalar multiplication by elements of a subfield $F$, has an undecidable set of consequences; for computable $F$, its ∀∀∀∃* consequences in the language without scalars already form an r.e.-complete set.

**Theorem (Avigad and Friedman).** Let $F$ be any subfield of $\mathbb R$. Let $T_{\mathrm{add}}[F]$ be the first-order theory of $\mathbb R$ in the language $0, 1, +, -, <$ together with unary function symbols $f_a$ ($a \in F$) interpreted as $x \mapsto ax$, and $T_{\mathrm{mult}}[F]$ the first-order theory of $\mathbb R$ in the language $0, 1, \times, \div, <$ with the same symbols $f_a$, where $x \div 0 = 0$. Let $T[F] = T_{\mathrm{add}}[F] \cup T_{\mathrm{mult}}[F]$, and let $T[F]^*$ be the theory in the language $0, 1, +, \times, <$ with constants $c_a$ ($a \in F$) axiomatized by: $0, +, <$ is an ordered abelian group; $1, \times, <$ is a divisible ordered abelian group on the positive elements; $c_{a+b} = c_a + c_b$, $c_{ab} = c_a \times c_b$, and $0 < c_a$ for $0 < a$; $c_{a+b} \times x = c_a \times x + c_b \times x$ and $c_a \times (x + y) = c_a \times x + c_a \times y$. Then

- the set of sentences in the language $0, 1, +, \times, <$ (no constants $c_a$) provable in $T[F]^*$, and the set of sentences in the language $0, 1, +, -, \times, \div, <$ (no symbols $f_a$) provable in $T[F]$, are undecidable;
- in fact, Hilbert's tenth problem reduces to the set of provable sentences of the form $\forall\forall\forall\exists^*$ in either case, so this set is r.e.-complete when $F$ is computable (with effective field operations and order), as $\mathbb Q$ and the real algebraic numbers are.

This is Theorem 11.9 of the source, proved by reducing solvability of Diophantine equations over the positive integers (Hilbert's tenth problem) through a model of $T[F]^*$ in which a set defined from three parameters $\mu, \kappa, \lambda$, with $\mu$ above every natural number, is exactly the set of positive integers (Theorem 11.7 and Corollary 11.8 there).

The source fixes a countable $F$ from Section 9 on, and its Theorem 11.9 says "complete r.e." without assuming $F$ computable. Membership needs that: by its Corollary 10.5 these consequences encode the existential theory of $F$, so for $F = \mathbb Q(\sqrt p : p \in S)$, with $S$ a set of primes that is not r.e., they are not r.e. Hardness holds for every $F$, since an uncountable $F$ reduces to a countable one: a derivation from $T[F]^*$ uses finitely many constants $c_a$, so it is a derivation from $T[F_0]^*$ for the subfield $F_0$ they generate.

By contrast, the universal fragment of $T[F]$ is decidable for every sufficiently computable $F$ (Theorem 7.3 of the source), and the three component theories $T_{\mathrm{add}}[F]$, $T_{\mathrm{mult}}[F]$ and their intersection admit quantifier elimination.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Computable subfields](../../../../Algebra/polynomials/difference-equations-in-sequences/computable-subfields.md)
- [Hilbert's tenth problem over a ring](../../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

For countable $F$, the proof builds models of $T[F]^*$ on a countable non-Archimedean real closed field $\mathcal R$ extending $F$ (Section 9). Each model keeps the $0$, $1$, $+$ and $<$ of $\mathcal R$ and multiplies by $x \times^* y = h^{-1}(h(x)h(y))$, for an order-preserving bijection $h$ of its domain with $h(0) = 0$, $h(1) = 1$ and $h(ax) = a \cdot h(x)$ for $a \in F$. Lemma 11.1 takes $\mu, \kappa, \lambda$ with $n < \mu$, $\mu^n < \kappa$ and $\kappa^n < \lambda$ for every $n \in \mathbb N$. For a model $M$ with elements $\mu, \kappa, \lambda$, property $(\ast)$ says that the set of $x$ with $1 \le x \le \mu$ and $(\kappa + x)(\lambda + x) = \kappa\lambda + \kappa x + \lambda x + x^2$ contains $1$ and is closed under $x \mapsto x + 1$ (property $(\ast)$ of the source); property $(\ast\ast)$ says that this set is exactly the positive integers of $M$. Theorem 11.7 builds a model with property $(\ast\ast)$, so a Diophantine equation $D$ is solvable in positive integers iff in every model with property $(\ast)$ it is solvable over that set (Corollary 11.8). This statement is expressible as a $\forall\forall\forall\exists^*$ sentence of the language $0, 1, +, \times, <$, which reduces solvability of Diophantine equations over the positive integers, an r.e.-complete problem by the Davis–Putnam–Robinson–Matiyasevich theorem, to provability in $T[F]^*$ and, via the translations of Lemmas 4.1 and 4.2, in $T[F]$.

## Sources

- J. Avigad and H. Friedman, "Combining decision procedures for the reals", *Logical Methods in Computer Science* 2(4), 2006, paper 4, pp. 1–42, <https://doi.org/10.2168/LMCS-2(4:4)2006>; numbers from arXiv:cs/0601134v4, <https://arxiv.org/abs/cs/0601134v4>: Section 4 (the theories $T[F]$ and $T[F]^*$, Lemmas 4.1 and 4.2), Theorem 7.3, Theorem 11.7, Corollary 11.8 and Theorem 11.9.
