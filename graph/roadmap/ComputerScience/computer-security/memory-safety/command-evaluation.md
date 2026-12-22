# Command evaluation in the memory-safe language

For each command $c$, its denotation
$[\![c]\!]$ maps an initial state $s=(l,m)$ to a final state or a fatal
$\mathrm{error}$, with $\bot$ denoting nontermination. Define it by first
recording allocations: write $C_c=[\![c]\!]_+$ for the partial function

$$
C_c:S\rightharpoonup
  (\mathcal P_{\mathrm{fin}}(I)\times S)\sqcup\{\mathrm{error}\}.
$$

Here $S$ is the state space and $\mathcal P_{\mathrm{fin}}(I)$ consists of the
finite sets of block identifiers. On success $C_c(s)=(A,s')$ records the
identifiers allocated during execution and the resulting state. Then
$[\![c]\!](s)=s'$. On error or divergence, $[\![c]\!]$ retains that result.

## Primitive commands

Write $E(e)=[\![e]\!](s)$ for evaluation in the input state. The following
rules give the changes on success. Unmentioned bindings stay unchanged, the
allocation set is empty except for allocation itself, and failure of a stated
condition gives $\mathrm{error}$.

- $\mathrm{skip}$ leaves $s$ unchanged. Assignment $x\leftarrow e$ sets $l(x)$ to $E(e)$, even when this value is $\mathrm{nil}$.
- A read $x\leftarrow[e]$ requires $E(e)=p\in\mathrm{dom}(m)$ and sets $l(x)$ to $m(p)$. A write $[e_1]\leftarrow e_2$ requires $E(e_1)=p\in\mathrm{dom}(m)$ and sets $m(p)$ to $E(e_2)$. Both tests concern the particular cell, not just its block.
- For $x\leftarrow\mathrm{alloc}(e)$ require $E(e)=n\in\mathbb Z$. Put $i=\mathrm{fresh}(\mathrm{ids}(s))$, where $\mathrm{fresh}$ chooses an identifier outside its finite argument. Set $l(x)$ to $(i,0)$ and add cells $(i,k)$ with value $0$ for all integers $0\le k<n$. The allocation set is $\{i\}$. For $n\le 0$ the range is empty, but the assignment and allocation set are the same as for positive sizes.
- For $\mathrm{free}(e)$ require $E(e)=(i,0)$ and $i\in\mathrm{blocks}(s)$. Remove every heap entry with identifier $i$. Some offset must have a cell, but it need not be offset zero. Stored pointers to the block in the remaining state are not rewritten.

## Control flow

For a partial function $f$ of the same type as $C_c$, the operation
$\mathrm{bind}(f,r)$ propagates $r=\bot$ or $r=\mathrm{error}$ unchanged.
For $r=(A,t)$, it evaluates $f(t)$, propagating divergence or error again
and turning a success $(B,u)$ into $(A\cup B,u)$. Thus
$C_{c_1;c_2}(s)=\mathrm{bind}(C_{c_2},C_{c_1}(s))$.

Let $\mathrm{select}(v,r_1,r_2)$ return $r_1$ for true, $r_2$ for false and
$\mathrm{error}$ for any other value $v$. The conditional with guard $e$ and
branches $c_1,c_2$ gives $\mathrm{select}(E(e),C_{c_1}(s),C_{c_2}(s))$.

For $\mathrm{while}\ e\ \mathrm{do}\ c\ \mathrm{end}$, take the Kleene least
fixed point of the functional $F$ given by

$$
F(f)(s)=\mathrm{select}\bigl([\![e]\!](s),
  \mathrm{bind}(f,C_c(s)),(\varnothing,s)\bigr).
$$

When the guard is true, the body runs first and the loop continues from its
result. This order is this page's convention. Fig. 6 prints the arguments of
$\mathrm{bind}$ the other way round, as $\mathrm{bind}(C_c,f(s))$. Read
literally, that order leaves every Kleene approximant of the fixed point
undefined at each state where the guard is true, so every loop entered with a
true guard would diverge. The source calls its while rule standard, and the order above
is the standard one. The approximation order
is extension of partial functions, with the everywhere undefined function at
the bottom. Reading the free $x$ in the printed order as the bound state $s$,
this means

$$
f\sqsubseteq g\quad\Longleftrightarrow\quad
\forall s\in S,\quad f(s)\ne\bot\ \Longrightarrow\ f(s)=g(s).
$$

## Depends on

- [Values and states of the memory-safe language](values-and-states.md)
- [Expressions and commands of the memory-safe language](expressions-and-commands.md)
- [Expression evaluation in the memory-safe language](expression-evaluation.md)
- [State operations for the memory-safety frame theorems](state-operations-for-frame-theorems.md)
- [Least fixed point of a Scott-continuous map](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md)

## Proof depends on

None.

## Sources

- A. Azevedo de Amorim, C. Hriţcu and B. C. Pierce, [*The Meaning of Memory Safety*](https://doi.org/10.1007/978-3-319-89722-6_4), POST 2018, §2, Fig. 1 and pp. 82–84 (commands, errors, freshness and initialization), §3.1, Fig. 2, p. 84 (identifiers), and Appendix, pp. 99–102, Figs. 3–6 (syntax, evaluation, auxiliary operations and command rules). The projection and approximation order are on p. 100; the allocation, free and loop clauses are those of Fig. 6, p. 102, and the text after it calls the while rule standard.
- The same authors, [*The Meaning of Memory Safety*, arXiv:1705.07354v3](https://arxiv.org/abs/1705.07354v3), §2, Fig. 1, pp. 4–5, §3.1, Fig. 2, p. 6, and Appendix, Figs. 3–6, pp. 20–22, with the projection, approximation order and fixed point on p. 23.
