# Decision problems for safe ASP(AC) programs

The inputs are finite safe programs. Variables are allowed, and there is no finiteness requirement on an answer set.

- **Answer-set existence (SAT).** Given $P$, is there an equilibrium model of $P$?
- **Strong equivalence (SE).** Given $P,Q$, do they have the same equilibrium models after every common extension?

More precisely, write $\operatorname{Eq}(P)$ for the set of equilibrium models of $P$, using the weak convention for undefined evaluations. The relation tested by SE is

$$
P\equiv_s Q \quad\Longleftrightarrow\quad
\forall E,\quad \operatorname{Eq}(P\cup E)=\operatorname{Eq}(Q\cup E).
$$

Here $E$ ranges over programs in the same setting, including the empty program. The finiteness and safety requirements on the two inputs are not restrictions on $E$. As in the paper's equivalence definition, use domain-independent programs: changing the domain while keeping the semirings fixed must preserve truth at each pointed here-and-there interpretation common to both signatures. The context can even have infinitely many rules.

**Semiring encodings.** Each semiring used is equipped with a strict total order and a polynomial-time computable injection $e$ into the natural numbers. Put $L(a)=\log_2 e(a)$, using positive codes here. For an efficient encoding, one constant $c\in\mathbb N$ must work for all elements $a,b$ and both operations $\circ\in\{\oplus,\otimes\}$:

$$
L(a\circ b)\le L(a)+L(b)+c,\qquad
L(-a)\le L(a)+c,\qquad L(a^{-1})\le L(a)+c .
$$

The unary conditions apply to the available inverse operations. Computing each output code from the operand codes and deciding the order must take polynomial time in the input lengths.

**Input convention.** Fix the semirings, their presentations and the domain in advance. Only the program text varies. Encode a program as a delimited list of rules, using parentheses for expressions and distinct tags for the different kinds of symbol. Write predicate indices and arities, variable indices, semiring indices and weight codes $e(a)$ in binary. Give domain constants fixed effective names, using the same name for a shared element. The empty list represents the empty program. SE takes two such lists over a common signature. This is a convention for writing the inputs, not a file format specified by the source.

## Remarks

The source's claims beyond the statement above. Examples admitting efficient encodings include the Boolean semiring, the usual arithmetic semirings on $\mathbb N,\mathbb Z,\mathbb Q$ and the max-plus semiring of Example 1 (Eiter and Kiesel, p. 898 and the paragraph following Definition 21 on p. 907).

## Depends on

- [Answer set programs with algebraic constraints](asp-ac-programs.md)
- [Equilibrium models of ASP(AC) programs](asp-ac-equilibrium-models.md)
- [Safety of ASP(AC) programs](asp-ac-safety.md)
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md)
- [Polynomial-time computability under given encodings](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time-with-encoding.md)

## Proof depends on

None.

## Sources

- T. Eiter and R. Kiesel, [*ASP(AC): Answer Set Programming with Algebraic Constraints*](https://doi.org/10.1017/S1471068420000393), Theory and Practice of Logic Programming 20(6), 2020, pp. 904–906, Definitions 14 and 19 and the paragraphs before Definition 19 and after Theorem 20 (domains and contexts); pp. 906–907, opening of §7 and Definition 21, equation (14) (inputs, questions and bounds on codes).
- Eiter and Kiesel, [supplement to the same article](https://www.cambridge.org/core/journals/theory-and-practice-of-logic-programming/article/asp-mathcal-a-mathcal-c-answer-set-programming-with-algebraic-constraints/BE331F83DA7FC84774F16D7C4D90610D#supplementary-materials-tab), §6.2, p. 25, proof of Theorem 20 (unrestricted rule sets).
