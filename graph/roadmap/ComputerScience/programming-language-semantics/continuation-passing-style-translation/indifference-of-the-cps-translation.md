# Plotkin: indifference of the CPS translation

On the image of the call-by-value continuation-passing translation, applied to the identity continuation, call-by-name and call-by-value evaluation return the same answer or both diverge.

**Theorem (Plotkin, 1975).** Consider untyped $\lambda$-terms (the pure fragment of Plotkin's languages, without constants), with values the variables and abstractions. Let $\mathrm{Eval}_V$ and $\mathrm{Eval}_N$ be the partial functions on closed terms given by call-by-value and call-by-name evaluation: weak reduction with no reduction under $\lambda$, contracting $(\lambda x. P)\, V \to P[V/x]$ only for a value $V$ after evaluating the operator and then the operand, respectively contracting $(\lambda x. P)\, Q \to P[Q/x]$ for any $Q$ after evaluating the operator, and returning the closed value reached, if any. Let $\overline{M}$ be the call-by-value CPS translation, $\overline{x} = \lambda k. k\, x$, $\overline{\lambda x. M} = \lambda k. k\, (\lambda x. \overline{M})$ and $\overline{M N} = \lambda k. \overline{M}\, (\lambda m. \overline{N}\, (\lambda n. m\, n\, k))$ with $k, m, n$ fresh, and let $I = \lambda x. x$. Then for every closed term $M$ and every term $A$,

$$
\mathrm{Eval}_V(\overline{M}\, I) = A \quad\Longleftrightarrow\quad \mathrm{Eval}_N(\overline{M}\, I) = A,
$$

where equality of terms is syntactic equality up to renaming of bound variables. In particular $\mathrm{Eval}_V(\overline{M}\, I)$ is undefined exactly when $\mathrm{Eval}_N(\overline{M}\, I)$ is undefined.

## Expansion

Call a term *argument-valued* when the argument of every application occurring in it is a value. Every term $\overline{M}$ is argument-valued (the arguments created by the translation are $x$, $\lambda x. \overline{M}$, continuations $\lambda m. \cdots$ and $\lambda n. \cdots$, and the variables $n$ and $k$), and so is $\overline{M}\, I$. The class is closed under substitution of a value for a variable, since a variable argument becomes a value and an abstraction stays an abstraction, so it is closed under contraction of a redex whose argument is a value.

On an argument-valued closed term, the next redex chosen by call-by-name evaluation is $(\lambda x. P)\, V$ with $V$ a value, which is also the next redex chosen by call-by-value evaluation, since evaluating an operand that is already a value takes no steps; the contracta coincide, and the result is again argument-valued. By induction on the number of steps the two evaluation sequences from $\overline{M}\, I$ are identical, so they reach the same value or both run forever. Plotkin's theorem covers his languages with constants, where the translation of constants and $\delta$-rules has to keep the invariant; the pure statement above is its constant-free case. Plotkin's companion simulation theorem, relating the call-by-value evaluation of $M$ itself to the evaluation of $\overline{M}\, I$ through a translation of values, is a separate result.

Key unstated prerequisites needed before this node is ready for formalization:

- Untyped terms up to $\alpha$-equivalence with capture-avoiding substitution, and the call-by-value and call-by-name weak evaluation relations as partial functions on closed terms.
- The call-by-value CPS translation with fresh-name conventions.
- The argument-valued invariant, its closure under value substitution, and the step-by-step coincidence of the two evaluation strategies on such terms.

## Depends on

- [Call-by-value CPS translation of terms](cps.md)

## Proof depends on

- [Call-by-value CPS translation of terms](cps.md)

## Sources

- G. D. Plotkin, "Call-by-name, call-by-value and the λ-calculus", *Theoretical Computer Science* 1(2) (1975), 125–159, [https://doi.org/10.1016/0304-3975(75)90017-1](https://doi.org/10.1016/0304-3975(75)90017-1) (the Indifference Theorem for the call-by-value CPS translation, stated for closed terms applied to the identity continuation).
