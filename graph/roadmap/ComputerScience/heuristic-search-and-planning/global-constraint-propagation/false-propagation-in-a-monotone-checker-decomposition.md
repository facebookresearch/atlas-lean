# False propagation in a monotone checker decomposition

Let $f_C$ be a consistency checker on the characteristic bits $b_{i,j}$ of a domain, with $0$ denoting failure. Suppose a well-formed monotone flat circuit with $g\ge 1$ gates, including input gates, and fan-in at most two computes $f_C$ at its last gate. The propagation statement holds for every such $g$.

Use the local Tseitin clauses with input variables $x_{i,j}$ and separate output $z$, without the at-most-one or at-least-one clauses of the direct encoding. Start with any partial assignment of the inputs and leave all auxiliary variables and $z$ unset. Unit propagation to a fixed point never assigns a previously unset input and never produces the empty clause. Each gate variable and the output then have their three-valued circuit values: in the order $0<\text{unset}<1$, AND takes the minimum and OR the maximum, with empty AND equal to $1$ and empty OR equal to $0$. The output copies the last gate.

In particular, let $F$ be any set of input indices. Set just the variables indexed by $F$ to false, leaving all other inputs unset. For comparison, define the total Boolean vector

$$
b^F_{i,j}=\begin{cases}0 &(i,j)\in F,\\1 &(i,j)\notin F.\end{cases}
$$

A gate is false after propagation exactly when it evaluates to $0$ on $b^F$. In particular,

$$
\text{unit propagation forces }\neg z\quad\Longleftrightarrow\quad f_C(b^F)=0.
$$

The ones in $b^F$ are for circuit evaluation only. The clauses have at most $7g+4$ literal occurrences and at most $g$ auxiliary variables. Thus a polynomial-size circuit family gives polynomial-size checker decompositions. The false-output equivalence can fail if a NOT gate is allowed.

## Depends on

- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md)
- [Local Tseitin clauses for a binary monotone circuit](local-tseitin-clauses-for-a-binary-monotone-circuit.md)
- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Circuits of fan-in at most two](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md)
- [Evaluation of a flat Boolean circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)

## Proof depends on

- [Soundness of unit-propagation conflicts](../../../Logic/propositional-logic/dpll-algorithm/soundness-of-unit-propagation-conflicts/not-cnf-sat-of-up-conflict.md)

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: the Tseitin encoding (Definition 6), Lemma 1, Corollary 1 and Example 3 of §4 (not read; unverified).
