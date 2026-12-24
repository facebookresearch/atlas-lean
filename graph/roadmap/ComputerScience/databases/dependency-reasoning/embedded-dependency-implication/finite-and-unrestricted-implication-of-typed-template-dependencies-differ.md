# Finite and unrestricted implication of typed template dependencies differ

There is a typed universe $U$ with the following property. Let each attribute $A \in U$ take as value set the tagged copy
$\mathbb{N} \times \{A\}$, and code pairs $(\Sigma, \sigma)$ of a finite set $\Sigma$ of typed
[template dependencies](template-dependency.md) over $U$ and one typed template dependency $\sigma$ over $U$ by natural
numbers. Then:

- the predicate "$\Sigma \models_f \sigma$" on such pairs is not
  [recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md);
- the predicate "$\Sigma \models \sigma$" on such pairs is not
  [co-recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md);
- there is such a pair with $\Sigma \models_f \sigma$ but not $\Sigma \models \sigma$.

## Depends on

- [Template and equality-generating dependencies](template-dependency.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Implication of template and equality-generating dependencies is recognizable and finite implication is co-recognizable](implication-of-template-dependencies-is-recognizable.md)
- [Implication and finite implication of typed template dependencies are undecidable](implication-of-typed-template-dependencies-is-undecidable.md)
- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Sources

- M. Y. Vardi, *The implication and finite implication problems for typed template dependencies*, J. Comput. System Sci. 28 (1984) 3–28; author's copy <https://www.cs.rice.edu/~vardi/papers/pods82rj.pdf>, p. 16 (after Theorem 2: the finite implication problem for typed template dependencies is not even partially solvable), pp. 6–7 (if finite implication always gave implication, both problems would be solvable), and p. 4, which credits a proof that the two implications differ for typed template dependencies to R. Fagin, D. Maier, J. D. Ullman and M. Yannakakis, *Tools for template dependencies*, SIAM J. Comput. 12 (1983) 36–58 (not read; unverified).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <https://webdam.di.ens.fr/Alice/pdfs/all.pdf>, Theorem 10.1.2(2) (p. 220), for typed dependencies.
