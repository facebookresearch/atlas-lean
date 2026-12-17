# Blackwell's sufficient conditions for a contraction

Let $X \subseteq \mathbb R^{K}$, let $B(X)$ be the space of bounded functions $X \to \mathbb R$ with the sup norm $\lVert f \rVert = \sup_{x \in X} |f(x)|$, and let $T \colon B(X) \to B(X)$ satisfy:

- (monotonicity) if $f, g \in B(X)$ and $f(x) \le g(x)$ for all $x \in X$, then $(Tf)(x) \le (Tg)(x)$ for all $x \in X$;
- (discounting) there is $\beta \in (0, 1)$ such that $[T(f + a)](x) \le (Tf)(x) + \beta a$ for all $f \in B(X)$, all real $a \ge 0$ and all $x \in X$, where $f + a$ is the function $x \mapsto f(x) + a$.

Then $T$ is a [contracting map](contracting-with.md) with constant $\beta$: $\lVert Tf - Tg \rVert \le \beta\,\lVert f - g \rVert$ for all $f, g \in B(X)$.

## Depends on

- [Contracting map](contracting-with.md)

## Proof depends on

The proof uses only the two conditions: since $f \le g + \lVert f - g \rVert$ pointwise, monotonicity and discounting give $Tf \le T(g + \lVert f - g \rVert) \le Tg + \beta\lVert f - g \rVert$ pointwise, and exchanging $f$ and $g$ gives the bound on $\lVert Tf - Tg \rVert$; it cites no outside theorem.

## Expansion

This page becomes ready once its statement is checked against the original source, D. Blackwell, "Discounted dynamic programming", *Annals of Mathematical Statistics* 36(1):226–235, 1965, where the theorem is still to be identified and verified. The statement and proof above follow the lecture notes listed under Sources.

- Prove that if $T$ satisfies monotonicity, then $(Tf)(x)\le\bigl(T(g+\lVert f-g\rVert)\bigr)(x)$ for all $f,g\in B(X)$ and $x\in X$ (Beker, 2018, proof of Theorem 2, p. 2).

## Sources

- P. F. Beker, *Fixed point theorems*, lecture notes for the pre-sessional advanced mathematics course EC9A0, Department of Economics, University of Warwick, <https://warwick.ac.uk/fac/soc/economics/current/mres/induction/adv-maths/lecture_notes_fixed_points.pdf> (version read: the PDF dated September 2018): Theorem 2 and its proof.
