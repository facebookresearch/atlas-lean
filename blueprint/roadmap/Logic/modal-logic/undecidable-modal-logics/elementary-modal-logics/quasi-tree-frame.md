# Quasi-tree frame

A Kripke frame $(W,R)$ is a *quasi-tree* if there is a rooted tree on the same set $W$, with tree edges $S$ directed away from the root, such that for all $w,v\in W$,

$$
\begin{aligned}
wRv\quad\Longleftrightarrow\quad &wSv\ \text{or}\\
&\big(w\text{ has at least seven distinct }R\text{-successors}\\
&\quad\text{and }v\text{ is reachable from }w\text{ along a positive-length }S\text{-path}\big).
\end{aligned}
$$

The second clause links ramified worlds to their strict descendants in the tree. The set of worlds need not be finite.

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Degree-guarded transitivity and grid clauses](degree-guarded-frame-clauses.md)
- [Rooted tree in a digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs-and-topological-orders/is-rooted-tree.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §2 (p. 144, ramified world) and §5.3 (p. 152, definition before Lemma 11 and the rooted construction in its proof).
