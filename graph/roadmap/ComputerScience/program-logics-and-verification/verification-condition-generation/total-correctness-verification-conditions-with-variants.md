# Total-correctness verification conditions with variants

Write $[P]\, C\, [Q]$ for a total-correctness specification with precondition $P$ and postcondition $Q$,
both assertions.
Use the [First-order integer arithmetic signature](../first-order-integer-arithmetic/arithmetic-language.md):
$0,1,+,\cdot,<$ and logical equality, with variables named by natural numbers. Its terms serve as
integer expressions and its formulas as guards and assertions, as in
[First-order arithmetic as an assertion language](../hoare-logic/first-order-arithmetic-as-an-assertion-language.md).
Let $E$ be a term, $S$ a guard and $R$ an assertion.

Annotate commands as in [Syntactic verification conditions](syntactic-verification-conditions.md),
with one addition: each loop carries a variant term $E$ immediately after its invariant $R$.
A sequence appends either an assignment or a nonassignment preceded by an assertion. There is no
empty sequence or skip. Write $Q[E/V]$ for capture-avoiding substitution of $E$ for the free
occurrences of variable $V$ in $Q$, and $E \ge 0$ for $\neg(E < 0)$.

The verification conditions are a list of formulas, with repetitions retained and no commands in
the formulas. Generate the list recursively in the order below. The assignment, conditional and
sequence clauses use the same rules as for partial correctness.

- For $[P]\ V := E\ [Q]$, take just $P \Rightarrow Q[E/V]$.
- For $[P]\ \mathtt{if}\ S\ \mathtt{then}\ C_1\ \mathtt{else}\ C_2\ [Q]$, take the conditions of
  $[P \wedge S]\, C_1\, [Q]$ followed by those of $[P \wedge \neg S]\, C_2\, [Q]$.
- For $[P]\ C_1;\ \{R\}\, C_2\ [Q]$ with $C_2$ not an assignment, take the conditions of
  $[P]\, C_1\, [R]$ followed by those of $[R]\, C_2\, [Q]$.
- For $[P]\ C_1;\ V := E\ [Q]$, take the conditions of $[P]\, C_1\, [Q[E/V]]$.
- For $[P]\ \mathtt{while}\ S\ \mathtt{do}\ \{R\}[E]\, C\ [Q]$, take $P \Rightarrow R$,
  $R \wedge \neg S \Rightarrow Q$ and $R \wedge S \Rightarrow E \ge 0$, followed by the conditions of
  $[R \wedge S \wedge (E = n)]\, C\, [R \wedge (E < n)]$.

The auxiliary variable $n$ must not occur in $P,C,S,R,E$ or $Q$. This definition chooses one more
than the largest variable name occurring in them, or $1$ if none occurs. Count free variables in
formulas. In a command, count assignment targets, variables of assigned terms and variants, and
free variables of guards, invariants and intervening assertions, including those in subcommands.

## Remarks

The source's claims beyond the statement above.

Gordon (§5.3) states the WHILE-rule for total correctness: from
$[P \wedge S \wedge (E = n)]\, C\, [P \wedge (E < n)]$ and $P \wedge S \Rightarrow E \ge 0$ infer
$[P]\ \mathtt{while}\ S\ \mathtt{do}\ C\ [P \wedge \neg S]$, where $E$ is an integer-valued expression
and the auxiliary variable $n$ does not occur in $P,C,S$ or $E$. Nipkow and Klein (§12.5, p. 212)
state a loop rule, While_fun, with a measure function from states to the natural numbers in place
of the variant.

Other pages state a related result: [Variant rule for while loops](../hoare-logic/while-variant.md),
with a variant valued in the natural numbers.

## Sources

- M. Gordon, [*Background reading on Hoare Logic*](https://www.cl.cam.ac.uk/archive/mjcg/HL/Notes/Notes.pdf),
  University of Cambridge Computer Laboratory, notes of 2 February 2016, §§3.3–3.4 (annotations and
  partial correctness), §5.3 (loop rule), §5.5 (variant notation) and §5.6 (verification
  conditions, allowing any fresh $n$).
- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.in.tum.de/concrete-semantics-brick.pdf),
  Springer, 2014, authors' copy, §12.5, p. 212 (rule While_fun).
