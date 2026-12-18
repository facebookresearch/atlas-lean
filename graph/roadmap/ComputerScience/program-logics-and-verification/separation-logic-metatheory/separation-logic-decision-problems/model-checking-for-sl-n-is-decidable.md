# Model checking for $\mathrm{SL}_{\mathbb{N}}$ is decidable

Let $\mathrm{SL}_{\mathbb{N}}$ be the first-order separation-logic fragment with terms $t ::= x \mid 0 \mid s(t)$ and formulas

$$
A ::= t = t \mid t \hookrightarrow t \mid \neg A \mid A \wedge A \mid A \vee A \mid \exists x\, A \mid \forall x\, A.
$$

Addresses and values are natural numbers, $0$ and $s$ denote zero and successor, a heap is a finite partial function $h : \mathbb{N} \rightharpoonup \mathbb{N}$, quantifiers range over $\mathbb{N}$, and a variable assignment is a map $\sigma : \mathrm{Var} \to \mathbb{N}$ extended structurally to terms by $\sigma(0) = 0$ and $\sigma(s(t)) = \sigma(t) + 1$. The points-to atom satisfies $\sigma, h \models t_1 \hookrightarrow t_2$ if and only if $\sigma(t_1) \in \mathrm{Dom}(h)$ and $h(\sigma(t_1)) = \sigma(t_2)$.

Given a formula $A$ of $\mathrm{SL}_{\mathbb{N}}$, the values $\sigma(x) \in \mathbb{N}$ for every free variable $x$ of $A$, and a finite heap $h$ specified by its finite graph, it is [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether $\sigma, h \models A$.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

- Prove that every $\mathrm{SL}_{\mathbb{N}}$ formula is equivalent to a prenex normal form formula (stated without proof in Ito and Tatsuta, 2026, arXiv:2507.00465v4, proof of Proposition 7.8, p. 22:26).
- Prove that for any $\mathrm{SL}_{\mathbb{N}}$ formula $\exists x\, B$ in which every variable of a finite set $V$ is already address-free in $B$, splitting at $\max \mathrm{Dom}(h)$ yields an equivalent formula $B'$ under $\sigma, h$ in which every variable of $V \cup \{x\}$ is address-free (Ito and Tatsuta, 2026, arXiv:2507.00465v4, Lemma 7.4, p. 22:25).
- Prove the corresponding universal quantifier case $\forall x\, B$ with every variable of $V$ already address-free in $B$ (stated without proof in Ito and Tatsuta, 2026, arXiv:2507.00465v4, Lemma 7.4, p. 22:25).
- Prove by induction on the quantifier prefix length $n$ that every prenex formula $Q_1 x_1 \cdots Q_n x_n\, B$ has an equivalent formula under $\sigma, h$ in which all of $x_1, \ldots, x_n$ are address-free (Ito and Tatsuta, 2026, arXiv:2507.00465v4, Lemma 7.6 and its proof, p. 22:26).
- Prove the same with value positions in place of address positions, using the bound $\max\{h(a) : a \in \mathrm{Dom}(h)\}$ (stated without proof in Ito and Tatsuta, 2026, arXiv:2507.00465v4, Lemma 7.7, p. 22:26).
- Prove that in the resulting address-free and value-free formula every points-to atom is closed, so replacing each by its truth value under $h$ leaves a formula of successor arithmetic equivalent to $A$ under $\sigma, h$ (Ito and Tatsuta, 2026, arXiv:2507.00465v4, proof of Proposition 7.8, pp. 22:26–22:27).
- Find a source for the decidability of successor arithmetic (the first-order theory of the natural numbers with zero, successor and equality; Ito and Tatsuta, 2026, Section 7, p. 22:24, cite Presburger, 1929).

## Sources

- Sohei Ito and Makoto Tatsuta, "Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic", *Logical Methods in Computer Science* 22(2), Article 22, 2026, pp. 22:1–22:30, <https://doi.org/10.46298/lmcs-22(2:22)2026>; read as [arXiv:2507.00465v4](https://arxiv.org/pdf/2507.00465v4.pdf) (published LMCS overlay PDF SHA-256 `93f8c1332e32bc1ead0e539cf03dfb566138a6f818415a707acb230bdc3221c5`): Definition 7.2 (p. 22:24), Lemmas 7.6–7.7 (p. 22:26), Proposition 7.8 (pp. 22:26–22:27).
