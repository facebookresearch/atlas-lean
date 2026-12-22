# Herstein–Milnor mixture-space theorem

A weak order on a mixture set that satisfies mixture continuity and preserves indifference under equal-weight mixing has a mixture-preserving utility representation, unique up to a positive affine transformation.

**Setting.** A *mixture set* is a set $M$ with a map $M \times [0,1] \times M \to M$, written $(p, \alpha, q) \mapsto p \alpha q$, such that for all $p, q \in M$ and $\alpha, \beta \in [0,1]$: $p 1 q = p$; $p \alpha q = q (1-\alpha) p$; and $(p \alpha q) \beta q = p (\alpha\beta) q$. Every convex subset of a real vector space, for example a set of simple lotteries or the Anscombe–Aumann acts, is a mixture set with $p \alpha q = \alpha p + (1-\alpha) q$. A function $U\colon M \to \mathbb{R}$ is *mixture-preserving* if $U(p \alpha q) = \alpha U(p) + (1-\alpha) U(q)$ for all $p, q \in M$ and $\alpha \in [0,1]$. For a binary relation $\succsim$ on $M$ with symmetric part $\sim$, the axioms are:

- *weak order*: $\succsim$ is complete and transitive;
- *mixture continuity*: for all $p, q, r \in M$ the sets $\{\alpha \in [0,1] : p \alpha q \succsim r\}$ and $\{\alpha \in [0,1] : r \succsim p \alpha q\}$ are closed in $[0,1]$;
- *independence*: for all $p, q, r \in M$, $p \sim q$ implies $p \tfrac12 r \sim q \tfrac12 r$.

**Theorem (Herstein–Milnor 1953).** If a relation $\succsim$ on a mixture set $M$ satisfies weak order, mixture continuity and independence, then there is a mixture-preserving $U\colon M \to \mathbb{R}$ such that $p \succsim q \iff U(p) \ge U(q)$ for all $p, q \in M$. If $U$ and $U'$ are mixture-preserving functions that both represent $\succsim$, then $U' = a U + b$ for some $a \gt 0$ and $b \in \mathbb{R}$.

## Depends on

- [Rational preference relation](../preference-relations-and-choice/preference.md)
- [Utility representation of a preference](../ordinal-utility-representation/represents.md)

## Expansion

- From the axioms, derive that $p \succ q$ implies $p \succ p \alpha q \succ q$ for $0 \lt \alpha \lt 1$, and that $p \alpha q \succ p \beta q$ whenever $p \succ q$ and $\alpha \gt \beta$.
- For $p_1 \succ p_0$, use mixture continuity to assign to each $r$ with $p_1 \succsim r \succsim p_0$ the unique $\alpha$ with $r \sim p_1 \alpha p_0$; set $U(r) = \alpha$ and prove that $U$ is mixture-preserving on this order interval.
- Extend $U$ to all of $M$ by rescaling the representations on a growing family of order intervals, which agree up to positive affine maps, and prove uniqueness up to positive affine transformations.

## Sources

- I. N. Herstein and J. Milnor, *An Axiomatic Approach to Measurable Utility*, *Econometrica* 21(2):291–297, 1953, [doi:10.2307/1905540](https://doi.org/10.2307/1905540), pp. 291–297 (mixture sets, the three axioms and the representation theorem with its uniqueness) (not read; unverified).
- David Schmeidler, *Subjective Probability and Expected Utility without Additivity*, *Econometrica* 57(3):571–587, 1989, [doi:10.2307/1911053](https://doi.org/10.2307/1911053), Section 2, von Neumann–Morgenstern Theorem, p. 577 (states the equivalent Jensen-form theorem for a convex subset of a linear space under weak order, strict independence and Archimedean continuity, citing Fishburn 1970 for the proof) (not read; unverified).
- Peter C. Fishburn, *Utility Theory for Decision Making*, Wiley, 1970, [DTIC AD0708563](https://apps.dtic.mil/sti/pdfs/AD0708563.pdf), Section 8.4 (mixture sets, after Herstein and Milnor, p. 110; Theorem 8.3, pp. 111–112; Theorem 8.4, pp. 112–113: on a mixture set, weak order, independence and the Archimedean axiom A1–A3 hold if and only if there is a mixture-preserving representation, unique up to a positive linear transformation).
- Tommaso Denti, *Expected Utility*, recitation notes for MIT 14.123 Microeconomic Theory III, Spring 2015, MIT OpenCourseWare, [MIT14_123S15_expected1.pdf](https://ocw.mit.edu/courses/14-123-microeconomic-theory-iii-spring-2015/b2353bc4abf8a109fb75bba0064b331d_MIT14_123S15_expected1.pdf), Axioms 1–3 and Theorem 1 (Herstein and Milnor 1953: on a convex set, weak order, mixture continuity and indifference preserved under equal-weight mixing hold if and only if there is a mixture-preserving representation).
