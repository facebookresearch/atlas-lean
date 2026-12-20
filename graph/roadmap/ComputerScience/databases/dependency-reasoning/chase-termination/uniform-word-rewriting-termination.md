# Uniform termination of word rewriting is Π⁰₂-complete

The input consists of a finite alphabet $A$ and a finite set $R$ of rewriting rules on $A$. Write $A^*$ for all finite words, including the empty word. A step replaces a factor $u$ by $v$ for a rule $(u,v)\in R$, so $xuy\to_R xvy$ for any $x,y\in A^*$. Both sides of a rule belong to $A^*$.

**Theorem.** The following problem is $\Pi^0_2$-complete under computable many-one reductions: does every derivation from every word terminate? In other words, there must be no sequence $(w_i)_{i\in\mathbb N}$ in $A^*$ with $w_i\to_R w_{i+1}$ for every $i$.

## Depends on

- [Rewriting rules](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/rule.md)
- [One-step rewriting](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/step.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [The emptiness index set is Π⁰₁-complete](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md)

## Proof depends on

- [TOT is Π⁰₂-complete and FIN is Σ⁰₂-complete](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/totality-and-finiteness-index-sets-are-complete.md)

## Sources

- Gösta Grahne and Adrian Onet, [*Anatomy of the Chase*](https://users.encs.concordia.ca/~grahne/papers/fundamenta-chase.pdf), Fundamenta Informaticae 157(3), 2018, §5, Definition 5.2(2) and the classification immediately after the definition, pp. 241–242.
- Jörg Endrullis, Herman Geuvers, Jakob Grue Simonsen and Hans Zantema, [*Levels of Undecidability in Rewriting*](https://joerg.endrullis.de/assets/papers/rewriting-undecidability-levels-2011.pdf), Information and Computation 209(2), 2011, §1.2 (string rewriting), Definitions 4.2–4.3 and Lemma 4.15(ii), pp. 5, 9 and 14 of the authors' version dated 17 January 2011.
