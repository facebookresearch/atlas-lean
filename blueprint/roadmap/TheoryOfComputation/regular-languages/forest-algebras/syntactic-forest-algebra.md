# Syntactic forest algebra of a forest language

Every forest language has a smallest forest algebra recognizing it, built exactly as the syntactic monoid of a word language is built from two-sided contexts.

Let $L \subseteq H_A$ be a forest language over a finite alphabet $A$. A forest algebra $(H, V)$ *recognizes* $L$ when there are a morphism $\alpha \colon A^\Delta \to (H, V)$ and a subset $X \subseteq H$ with $L = \alpha^{-1}(X)$. Define an equivalence $\sim_L$ on forests by $s \sim_L s'$ when, for every context $p \in V_A$, the forests $ps$ and $ps'$ are both in $L$ or both outside $L$; define $\sim_L$ on contexts by $p \sim_L p'$ when $ps \sim_L p's$ for every forest $s$. These two relations form a congruence of the free forest algebra $A^\Delta$, and the quotient $(H_L, V_L)$ is the *syntactic forest algebra* of $L$; the projection $\alpha_L \colon A^\Delta \to (H_L, V_L)$ is the *syntactic morphism*.

The syntactic morphism recognizes $L$ and is minimal: it is surjective, and it factors through every surjective morphism recognizing $L$. In particular $(H_L, V_L)$ divides every forest algebra that recognizes $L$, division meaning being a quotient of a subalgebra.

**Remarks.** Contexts here include those whose hole has no parent, such as $\square + t$, so two forests are equivalent only if they behave the same when siblings are added beside them, not only when they are placed below a node. For the language of forests having a node labelled $a$, two forests are equivalent exactly when both or neither contain an $a$, and the syntactic forest algebra is the two-element algebra $\{0, 1\}$ with maximum as addition described on the [forest algebra](forest-algebra.md) page.

## Depends on

- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Expansion

Separate pages could state that $\sim_L$ is a congruence of $A^\Delta$ and the minimality property (factorization through every recognizing morphism) as lemmas, with the definition of division of forest algebras; Bojańczyk, Straubing and Walukiewicz prove that division and transformation-monoid division coincide (Section 4.2, Lemma 4.1).

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 4.2 (recognition, syntactic morphism and syntactic forest algebra, minimality, the syntactic congruence on forests, and division). Section 4.2 states the factorization for every homomorphism that recognizes $L$; the surjective form is the one that holds.
- M. Bojańczyk and I. Walukiewicz, "Forest algebras", in J. Flum, E. Grädel and T. Wilke (eds.), *Logic and Automata: History and Perspectives*, Texts in Logic and Games 2, Amsterdam University Press, 2008, 107–132; preprint [hal-00105796v1](https://hal.science/hal-00105796v1), 2006: Definition 2 (a language is recognized by a surjective morphism) and Proposition 5 (every morphism that recognizes $L$, and so is surjective, factors through the syntactic morphism), numbered as in the preprint, for $(A,B)$-forests and their fat syntactic morphism.
- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 3, paragraph after the universal property (the relations $\sim_L$ on forests and on contexts, the congruence, the quotient $(H_L, V_L)$ and the syntactic morphism $\alpha_L$, which recognizes $L$).
