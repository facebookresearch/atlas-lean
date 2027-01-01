# Unary step tests for two counters

Fix a two-counter program with initial label $q_0$ and halt label $h$, which leaves a halted configuration unchanged. Assume conditions 1 to 3, 8 and 9 of the counter-machine encoding. Require the state field of each configuration to denote a control label. A zero counter is represented by any element of $Z$; increment follows $S$, positive decrement follows $S$ backwards, and an unchanged field repeats the same element. These are local tests, not an assertion that every element lies on a chain from zero.

Use $S,Z,C,P_q$ and the unary brackets as in the [uniqueness tests](unary-tests-for-successors-and-unique-configurations.md). Put

$$
A=[C(t,s,\bar a)]_t,\quad A_q=[C(t,s,\bar a)\land P_q(s)]_t,\quad
Z_i=[C(t,s,\bar a)\land Z(a_i)]_t
$$

for the two counter fields $\bar a=(a_1,a_2)$. Use the body

$$
B=C(t,s,\bar a)\land S(t,u)\land C(u,r,\bar b),\qquad E=[B]_t.
$$

Write $D(p,\Delta)$ for $[B\land P_p(r)\land\Delta]_t$. Here $\Delta$ specifies each field by repeating a variable for no change, by $S(a_i,b_i)$ for increment or by $S(b_i,a_i)$ for decrement. Write $0$ for no change to either field and $+i,-i$ for changing just field $i$.

The requirement that all labels are valid and conditions 4 to 7 hold with the above step convention is equivalent to these unary tests:

- $A\subseteq\bigcup_q A_q$, $Z$ nonempty, $Z\subseteq A_{q_0}\cap Z_1\cap Z_2$, $A_h$ nonempty and $A\setminus A_h\subseteq E$.
- For every label $q$, require $A_q\cap E\subseteq V_q$. For increment of $i$ going to $p$, take $V_q=D(p,+i)$. For decrement going to $p$, take

$$
V_q=(Z_i\cap D(p,0))\cup(\neg Z_i\cap D(p,-i)).
$$

For a jump to $p$ on zero with fall-through $r'$ take

$$
V_q=(Z_i\cap D(p,0))\cup(\neg Z_i\cap D(r',0)).
$$

For $h$ take $V_h=D(h,0)$. Complements and unions are in the outer formula, not in a view body.

## Depends on

- [The unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md)
- [First-order queries over unary conjunctive views](first-order-unary-conjunctive-view-queries.md)
- [Conjunctive queries with inequalities](../conjunctive-queries/conjunctive-queries-with-inequalities.md)
- [One step of a counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-step.md): use two registers and a single halt label for all positions beyond the program.
- [Unary tests for successors and unique configurations](unary-tests-for-successors-and-unique-configurations.md)

## Proof depends on

None.

## Expansion

Show that separate witnesses at $t$ cannot choose different current tuples, successors or next tuples. No rule forces an isolated halting time to have a predecessor.

## Sources

Derived here from the nine local conditions. For the reduction see James Bailey, Guozhu Dong and Anthony Widjaja To, *Logical Queries over Views: Decidability and Expressiveness*, arXiv:0803.2559v1, §5, proof of Theorem 5.1.
