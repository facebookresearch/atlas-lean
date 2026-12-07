# Valid verification conditions guarantee safe execution

Let $C$ be a loop-free verification command with total expressions and tests. Let $P$ and $Q$ be first-order assertions over integer stores. Suppose

$$
\models P\Rightarrow W(C,Q),
$$

where validity means truth in every store in the chosen integer interpretation. Then from **every** store satisfying $P$, no execution of $C$ fails an assertion and every successful execution finishes in a store satisfying $Q$. Discarded paths do not have to establish $Q$. The claim does not require any path to succeed.

Check `assume P; C; assert Q` against `true`. Failure can occur either inside $C$ or at the final assertion. Working backward through the initial assumption and final assertion gives the formula $P\Rightarrow W(C,Q\land\mathsf{true})$. It is not the displayed formula, but it is true in the same stores. A state-only [weakest liberal precondition for IMP](../../hoare-logic/wlp.md) also constrains terminating states, but has no distinguished assertion-failure outcome.

## Depends on

- [Executions of verification commands](executions.md)
- [Weakest preconditions of verification commands](weakest-preconditions.md)

## Worked examples

`assert false; assume false` fails in every store; reversing the commands discards the path before the assertion. A successful nondeterministic choice does not excuse a failing one: the verification condition for `havoc x; assert x > 0` with postcondition `true` is refuted by $x=0$. With `assume x > 0` before the assertion, the corresponding condition is $\forall x.\,x>0\Rightarrow(x>0\land\mathsf{true})$, which is valid.

To see why substitution must avoid capture, take `x := y; havoc y` and the postcondition $x=y$. Working backward gives $(\forall y.\,x=y)[y/x]$, that is, $\forall z.\,y=z$ with $z$ fresh. This is false over the integers: `x` retains the original value of `y`, but `havoc y` can choose a different integer. Capturing the free $y$ instead would give the always-true $\forall y.\,y=y$.

## Proof depends on

- [Weakest preconditions of verification commands](weakest-preconditions.md)

## Proof sketch

Induct on $C$, using the equation for each command constructor. At a choice both branches must be safe, and `havoc` requires all assigned values.

For assignment, let $v$ be the old value of $e$ in $s$. The required substitution law is $s\models Q[e/x]$ if and only if $s[x\mapsto v]\models Q$, including when $Q$ contains quantifiers introduced by `havoc`. In the [realization law for substitution of free variables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L429 "FirstOrder.Language.BoundedFormula.realize_subst"), take the substitution that sends $x$ to $e$ and each other variable $y$ to the term $y$. Evaluating that substitution in $s$ gives exactly $s[x\mapsto v]$. Bound-variable assignments stay unchanged; this is not substitution for the innermost bound variable.

## Sources

- Peter Müller, [*Building Deductive Program Verifiers*](https://pm.inf.ethz.ch/publications/Mueller19.pdf), §§2.1–2.2: correctness as absence of failure, validity of the verification condition, substitution, and the assumption/body/assertion encoding of a specification.
- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §3, “Assignment”, pp. L11.4–L11.5: for a formula without program modalities, the weakest precondition of `x := e` is the capture-avoiding substitution of $e$ for $x$, equivalently $\forall x'.\,x'=e\rightarrow Q(x')$ for a fresh $x'$.
