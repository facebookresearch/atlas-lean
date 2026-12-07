# Second-order unification with two second-order variables is undecidable

Over a suitable finite signature, second-order unification stays undecidable for systems with at most two second-order variables and no first-order variables, even when all arguments of variables are ground terms of bounded depth and the second-order variables occur at most five times.

**Theorem (Levy and Veanes).** There are an integer $n$ and a finite signature with at least one constant over which [second-order unification](second-order-unification-problems.md), with function variables as the second-order variables and individual variables as the first-order variables, is undecidable for systems of equations in which

1. the arguments of all variables are ground terms,
2. these arguments have depth less than $n$,
3. all variables have arity less than $n$,
4. second-order variables have at most five occurrences in total, and
5. there are at most two second-order variables and no first-order variables.

This is case (b) of Corollary 16 of the source; conditions 1–4 are common to its two cases. Levy and Veanes remark, without giving the proof, that the corollary remains true over a signature consisting of a single constant and a single function symbol of arity greater than one, by encoding techniques of Farmer. Signatures are assumed to contain a constant (Section 2), and some function symbol of arity at least two is needed: second-order unification over unary function symbols only (monadic second-order unification) is decidable (Section 7, item 3).

Case (a) of Corollary 16, with a single second-order variable and first-order variables allowed, is [simple second-order unification with one second-order variable](simple-unification-with-one-function-variable.md). Without the conditions on arguments, one second-order variable occurring at most twice already gives undecidability when first-order variables may occur ([Ganzinger, Jacquemard and Veanes](second-order-unification-with-one-function.md)), and so does, modulo associativity, one second-order variable without first-order variables ([Cerna and Parsert](associative-second-order-ground-unification-is.md)).

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- Levy and Veanes, Theorem 14 and Corollary 15: a machine-acceptance encoding followed by a fixed universal-machine instance. Section 4 supplies the prescribed variable and occurrence transformations. A bare undecidable machine predicate does not give this bounded equation family.
- [Some multi-stack machine has an undecidable halting set](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## Expansion

Levy and Veanes prove Corollary 16 in Section 6 of the source by a direct encoding of the halting problem, without Goldfarb's theorem; the paper calls it a simpler proof of Schubert's result. For a fixed deterministic Turing machine $M$ that erases its tape before accepting, two second-order equations $S^M_{sp}(X, F)$ and $S^M_{mv}(F, G)$ are built, using the lemmas of Section 3 relating rigid reachability to second-order equations, so that, with $\ulcorner q_0 v_0 \urcorner$ the term representing the initial configuration on input $v_0$, $\{S^M_{sp}(\ulcorner q_0 v_0 \urcorner, F), S^M_{mv}(F, G)\}$ is solvable exactly when $M$ accepts $v_0$ (Theorem 14). Taking for $M$ a universal machine gives a fixed system $S_u(X, F, G)$ of two equations, $F(\vec t_1) \overset{?}{=} f(X, F(\vec t_2))$ and $G(\vec t_3) \overset{?}{=} g(F(\vec t_4), G(\vec t_5))$ with ground arguments of depth at most $2$, whose solvability for a given ground term substituted for $X$ is undecidable (Corollary 15). After that substitution the system has the two second-order variables $F$ and $G$, five occurrences of them and no first-order variable; the source derives Corollary 16 from the structure of $S_u$ and the results of its Section 4. The reduction needs one fixed machine with an undecidable acceptance problem.

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>, whose numbering is used here: Section 2 (signatures with at least one constant; simple equations), Section 6 with Theorem 14, Corollary 15, Corollary 16 and the remark after it, and Section 7, items 3 and 10.
