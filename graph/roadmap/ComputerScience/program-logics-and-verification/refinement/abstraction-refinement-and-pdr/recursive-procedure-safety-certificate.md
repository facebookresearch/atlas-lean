# Inductive safety certificates for recursive procedure summaries

Fix a first-order signature $S$ and an $S$-theory $T$. Let $\mathcal A$ be a finite set of procedures with a distinguished main procedure $M\in\mathcal A$. For each $P\in\mathcal A$, let $\mathbf v_P$ and $\boldsymbol\ell_P$ be finite, disjoint tuples of distinct interface and local variables, respectively. Give each procedure $P$ a separate predicate symbol $\Sigma_P$ outside $S$, of arity $|\mathbf v_P|$. Its body $\beta_P$ is a quantifier-free first-order formula over $S$ and the procedure predicates, with free variables only in $\mathbf v_P$ and $\boldsymbol\ell_P$. Every procedure predicate occurs only positively: in negation normal form, no call atom is negated. In each call atom $\Sigma_Q(\mathbf t)$, the argument tuple $\mathbf t$ consists of $|\mathbf v_Q|$ terms over $S$. Let $\psi$ be an $S$-formula with free variables only in $\mathbf v_M$.

A formula environment $\Pi$ assigns to each $\Sigma_P$ an $S$-formula $\pi_P$ with free variables only in $\mathbf v_P$. Write $\beta_P[\Pi]$ for the result of simultaneously replacing each call atom $\Sigma_Q(\mathbf t)$ by $\pi_Q$ with $\mathbf t$ substituted for $\mathbf v_Q$, avoiding variable capture. The environment is an inductive safety certificate for $\psi$ if

$$
\models_T\forall\mathbf v_M\,(\pi_M\Rightarrow\psi)
\qquad\text{and}\qquad
\models_T\forall\mathbf v_P\,\forall\boldsymbol\ell_P\,(\beta_P[\Pi]\Rightarrow\pi_P)
\quad\text{for every }P\in\mathcal A.
$$

Here $\models_T$ denotes truth in every model of $T$, and an empty tuple contributes no quantifiers.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Komuravelli, A. Gurfinkel, and S. Chaki, "SMT-based Model Checking for Recursive Programs", CAV (2014), arXiv:1405.4028v2, Section 3, p. 7, definition of a safety proof.
