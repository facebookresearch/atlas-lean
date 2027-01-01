# Diamond rules for two-counter instructions

Let $M$ have labels $1,\ldots,n$. Use the [block encoding](two-counter-configurations-in-time-blocks.md)
with label predicates $P_1,\ldots,P_n$, counter marks $X$ and unmarked
points $Z$. Give the predicates $S,C,A,R$ the numbers $n+2,\ldots,n+5$
in that order. The predicate $S$ selects a point. The actions $C,A,R$ mean
copy, add one mark, and remove one mark, respectively.

For a predicate $H$, write $\bigcirc H$ for $\Box_{+,[4,4]}H$. The program $\Pi_M^\circ$
consists of the following rules. Include the constraints

$$
\begin{aligned}
\bot &\leftarrow P_i\wedge P_j &&(1\le i < j\le n),\\
\bot &\leftarrow X\wedge Z,\\
\bot &\leftarrow S\wedge\Diamond_{+,(0,1)}S,\\
\bot &\leftarrow A\wedge S\wedge X,\\
\bot &\leftarrow R\wedge S\wedge Z.
\end{aligned}
$$

For each instruction at $i < n$ on counter $r\in\{1,2\}$, form branches with body $G$,
target label $h$, and actions $U_1,U_2$. Always set $U_{3-r}=C$. Use $I_1=(1,2)$
and $I_2=(3,4)$.

- For an increment, take $G=P_i$, the instruction target $h$ and $U_r=A$.
- For a test, use $G=P_i\wedge\Box_{+,I_r}Z$ with the zero target and
  $U_r=C$. Also use $G=P_i\wedge\Diamond_{+,I_r}X$ with the positive
  target and $U_r=R$.

For each branch include the following three rules, using the branch body
as a conjunction of atoms.

$$
\bigcirc P_h\leftarrow G,\qquad
\Box_{+,I_1}U_1\leftarrow G,\qquad
\Box_{+,I_2}U_2\leftarrow G.
$$

When $U_r$ is $A$ or $R$, also include $\Diamond_{+,I_r}S\leftarrow G$.

Finally include these rules for updating the counter intervals. In the
schemes, $L$ ranges over $X,Z$, $U$ over $A,R$ and $d$ over $+,-$.

$$
\begin{aligned}
\bigcirc L &\leftarrow C\wedge L,\\
\bigcirc L &\leftarrow U\wedge L\wedge\Diamond_{d,(0,1)}S,\\
\bigcirc X &\leftarrow A\wedge S,\\
\bigcirc Z &\leftarrow R\wedge S.
\end{aligned}
$$

The full program $\Pi_M$ adds just the constraint $\bot\leftarrow P_n$
to $\Pi_M^\circ$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Time intervals and metric ranges](datalogmtl-time-intervals.md)
- [Propositional metric atoms](datalogmtl-propositional-atoms.md)
- [Inputs for propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-inputs.md)
- [Two-counter configurations in real-time blocks](two-counter-configurations-in-time-blocks.md)

## Proof depends on

None.

## Expansion

Check that expanding every scheme gives legal rules with nonempty bodies.
Check both test targets even when they coincide, the open range excluding
delay zero in the copying rules, and the empty instruction list for $n=1$.

## Sources

These rules are defined here using the [syntax with diamond heads](datalogmtl-diamond-inputs.md).
