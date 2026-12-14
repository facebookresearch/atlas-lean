# Mason–Talcott: the CIU theorem

In Mason and Talcott's call-by-value lambda calculus with mutable cells, two expressions are operationally equivalent exactly when no closed instance of them is distinguished by termination in any memory context and reduction context.

**Theorem (Mason and Talcott, 1991).** Let the language be the untyped call-by-value $\lambda$-calculus extended with atoms (among them the truth values), a conditional, the recognizers $\mathsf{atom?}$ and $\mathsf{cell?}$, the equality test $\mathsf{eq?}$ on atoms and cells, and the memory operations $\mathsf{mk}$ (allocate a new cell holding a given value), $\mathsf{get}$ (read a cell) and $\mathsf{set}$ (update a cell). Values are variables, atoms and $\lambda$-abstractions; evaluation is the source's single-step reduction on closed descriptions consisting of a memory and an expression, with evaluation in reduction contexts $R$, the contexts whose hole is in the next position to be evaluated. A *memory context* $\Gamma$ is a context that allocates finitely many cells, binds them to variables, initializes each with a value that may mention the cells, and then evaluates its hole. Write $e \downarrow$ when the closed expression $e$ evaluates to a value. Two expressions $e_0, e_1$ are *operationally equivalent*, $e_0 \cong e_1$, if $C[e_0] \downarrow \Leftrightarrow C[e_1] \downarrow$ for every context $C$ closing both, where the hole of $C$ may lie under binders. Then $e_0 \cong e_1$ if and only if for every substitution $\sigma$ of values for the free variables of $e_0$ and $e_1$, every memory context $\Gamma$ and every reduction context $R$ such that the results are closed,

$$
\Gamma[R[e_0 \sigma]] \downarrow \quad\Longleftrightarrow\quad \Gamma[R[e_1 \sigma]] \downarrow.
$$

## Expansion

The condition on the right is ciu-equivalence: equivalence of all *c*losed *i*nstances of *u*ses. Operational equivalence implies it, since a value substitution followed by a memory context and a reduction context can be realized by a single closing context, binding the free variables by $\lambda$-abstractions applied to the values. The converse is the substance: one shows that ciu-equivalence is preserved by every expression constructor, in particular by $\lambda$-abstraction, whose body is only ever evaluated after a value has been substituted for the bound variable. The proof is an operational argument on computation sequences in memory, tracing how an occurrence of $e_0$ inside an arbitrary context is either never evaluated or reaches a reduction position under some memory and some value substitution, where it can be replaced by $e_1$ without changing termination. The theorem gives a smaller family of tests than all contexts; it does not by itself give a decision procedure for operational equivalence.

The theorem depends on the particular operations of the language: an operator that inspected the syntax of an unevaluated argument would separate expressions that every evaluation context treats alike, so a version for another language needs its own proof. Operational equivalence is the generic notion of contextual equivalence, instantiated with the one-sorted context algebra of this calculus and the single observation of evaluation to a value. The proof needs the calculus-specific lemmas listed below. For comparison only, and not as prerequisites: the typed call-by-name analogue for PCF, with closing substitutions of closed terms and applicative tests, is [Milner's context lemma for PCF](ctx-approx-iff-ciu-approx.md), with its equivalence form [Contextual equivalence in PCF is CIU approximation in both directions](ctx-equiv-iff-mutual-ciu-approx.md); neither is used here, since the languages, evaluation orders and tests differ.

Key unstated prerequisites needed before this node is ready for formalization:

- The syntax, values, reduction contexts, memories and single-step reduction of the calculus with $\mathsf{mk}$, $\mathsf{get}$ and $\mathsf{set}$, with unique decomposition of non-value expressions.
- Memory contexts, closing value substitutions and the termination predicate.
- Operational equivalence over arbitrary contexts and ciu-equivalence over closed instances of uses.
- The operational lemma that ciu-equivalence is a congruence, in particular that it is preserved by $\lambda$-abstraction, from which the theorem follows.
- The lemma that a value substitution, memory context and reduction context can be realized by a single closing context, giving the easy direction.

## Depends on

- [Contextual equivalence](operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-equiv.md)

## Proof depends on

- [Contextual equivalence](operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-equiv.md)

## Sources

- I. A. Mason and C. L. Talcott, "Equivalence in functional languages with effects", *Journal of Functional Programming* 1(3) (1991), 287–327, [https://doi.org/10.1017/S0956796800000125](https://doi.org/10.1017/S0956796800000125) (the call-by-value calculus with memory operations, memory contexts and reduction contexts, operational equivalence, and the ciu theorem).
