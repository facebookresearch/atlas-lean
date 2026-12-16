# Semisimple modules and complements

Let $M$ be a left module over a ring $R$ with identity. The module $M$ is
**semisimple** if each submodule $U\subseteq M$ has a complement: there is a submodule
$V\subseteq M$ satisfying

$$
U+V=M\qquad\text{and}\qquad U\cap V=0.
$$

In other words, every submodule is a direct summand. The definition includes the zero
module and places no finiteness condition on $M$.

## Sources

- Rutgers, [*Mathematics 552, Algebra II*](https://sites.math.rutgers.edu/~tunnell/courses/552/552-sp21/AWnew.pdf), Spring 2021, §1.4, first lemma, conditions (2)–(3), p. 2.
- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, Chapter IV, Corollary 1.5(a), (c), p. 121 (finitely generated modules over a finite-dimensional algebra over a field, as specified on p. 119).
- Pinned formal statement: [IsSemisimpleModule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/Basic.lean#L65 "IsSemisimpleModule").
