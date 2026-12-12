# A level-$E_i$ expression accepting a test word also accepts a mismatch

Fix $i\geq1$ and an expression $s\in E_i$ in which different binding occurrences use different variable names. For every subexpression $t$ of $s$, let $|A(t)|$ be the number of states of its level automaton and $|\mathrm{var}(t)|$ the number of its variables, free or bound. Choose a natural number $n$ such that, for every such $t$,

$$
n>|A(t)|+1 \qquad\text{and}\qquad n>|\mathrm{var}(t)|+1.
$$

Let $\nu$ be a valuation of the free variables of $s$. For all data words $x,z$, if $x\,u_{i,n}\,z\in L(s,\nu)$, then there exists $v\in\mathrm{Mismatch}_{i,n}$ such that $x\,v\,z\in L(s,\nu)$. The outside words and the valuation are the same on both sides.

## Proof sketch

The source inducts on $i$. A run in the acyclic $E_i$ control has few enough transitions that one transition reads at least $n$ whole blocks of the test word. At level one, the enclosed $F_0$ run can test its input only against the current valuation. One of the $n$ closing letters has a datum outside its range and can be changed. At higher levels, if a transition of the enclosed $F_{i-1}$ run reads an entire $u_{i-1,n}$, apply the induction hypothesis there. Otherwise, the opening and closing letters of each of the $n$ blocks are read separately. The source changes a datum outside the valuation consistently within the factor reading its closing letter, leaving that factor accepted and introducing a mismatch.

## Expansion

The last case requires showing that the changed transition factor remains accepted under the same valuation. Appendix A.2 indicates structural induction for this step; merely choosing a different closing datum does not establish it.

## Depends on

- [Regular expressions with binding, their variables and their levels](regular-expressions-with-binding-and-levels.md)
- [Level automata and their runs](rewb-level-automata.md)
- [Test words and their mismatch sets](rewb-mismatch-words.md)

## Proof depends on

- [Acceptance by a level automaton agrees with the expression's language](rewb-level-automata.md)

## Sources

- M. Praveen and B. Srivathsan, [*Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity*](https://doi.org/10.4230/LIPIcs.ICALP.2016.117), ICALP 2016, §3, Lemma 3.2 and proof idea, p. 117:6. The [full version](https://arxiv.org/abs/1603.00658v2), Appendix A.2, pp. 14–15, gives the base case and induction step.
