# Satisfaction after substitution for free variables

Let $L$ be a first-order language and $M$ an $L$-structure. Its domain, also denoted by $M$, need not be nonempty. Let $X$ and $Y$ be sets of variable names. Take an $L$-formula $Q$ with free variables in $X$ and $n \geq 0$ bound variables already in scope, indexed by $0,\ldots,n-1$. Quantifiers inside $Q$ can bind further variables.

For each $a \in X$, choose an $L$-term $t_a$ in variables from $Y$. Write $Q[t]$ for the simultaneous replacement of each free occurrence of $a$ by $t_a$, leaving bound occurrences alone and keeping all variables of the inserted terms free. For an assignment $v:Y\to M$, write $e^M(v)$ for the value of a term $e$ under $v$. Let $b\in M^n$ give the values of the bound variables in scope. Write $M,v,b\models F$ when $F$ is true with these free and bound variable assignments.

$$
M,v,b\models Q[t]\quad\Longleftrightarrow\quad M,(a\mapsto t_a^M(v)),b\models Q.
$$

## Sources

- Mathlib, [FirstOrder.Language.BoundedFormula.realize_subst](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L429-L437), with [the substitution operation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Syntax.lean#L596-L600).
- E. Pacuit, [*Notes on First Order Logic*](https://ai.stanford.edu/~epacuit/classes/symblogic-fall2012/fol-notes.pdf), PHIL370, 30 November 2012, Definition 1.6 and Lemma 2.11 with its proof: the single-variable case for a term substitutable for $x$ in $Q$, so that no variable is captured.
