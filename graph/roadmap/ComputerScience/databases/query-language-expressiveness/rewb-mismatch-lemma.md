# A level-$E_i$ expression accepting a test word also accepts a mismatch

Fix $i\geq1$ and an expression $s\in E_i$ in which different binding occurrences use different variable names. For every subexpression $t$ of $s$, let $|A(t)|$ be the number of states of its level automaton and $|\mathrm{var}(t)|$ the number of its variables, free or bound. Choose a natural number $n$ such that, for every such $t$,

$$
n>|A(t)|+1 \qquad\text{and}\qquad n>|\mathrm{var}(t)|+1.
$$

Let $\nu$ be a valuation of the free variables of $s$. For all data words $x,z$, if $x\,u_{i,n}\,z\in L(s,\nu)$, then there exists $v\in\mathrm{Mismatch}_{i,n}$ such that $x\,v\,z\in L(s,\nu)$. The outside words and the valuation are the same on both sides.

## Proof sketch

Praveen and Srivathsan's argument (Appendix A.2, pp. 14–15) uses the language agreement claimed in their [Lemma A.1](rewb-level-automata.md) to pass from expression membership to a run and back. They induct on $i$. In the acyclic $E_i$ control, one transition reads at least $n$ whole blocks of the test word. At level one, the enclosed $F_0$ run tests its input only against the current valuation; one of the $n$ closing letters has a datum outside its range. At higher levels, if a transition of the enclosed $F_{i-1}$ run reads an entire $u_{i-1,n}$, the authors apply the induction hypothesis there. Otherwise the opening and closing letters of each block are read separately. The authors change a datum outside the valuation consistently within the factor reading its closing letter and appeal to structural induction to preserve acceptance of that factor.

## Depends on

- [Regular expressions with binding, their variables and their levels](regular-expressions-with-binding-and-levels.md)
- [Level automata and their runs](rewb-level-automata.md)
- [Test words and their mismatch sets](rewb-mismatch-words.md)

## Proof depends on

- [The language agreement claimed in Lemma A.1](rewb-level-automata.md)

## Sources

- M. Praveen and B. Srivathsan, [*Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity*](https://doi.org/10.4230/LIPIcs.ICALP.2016.117), ICALP 2016, §3, Lemma 3.2 and proof idea, p. 117:6. The [full version](https://arxiv.org/abs/1603.00658v2), Appendix A.2, pp. 14–15, gives the base case and induction step.
