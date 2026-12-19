# Deterministic NC algorithm for the Lovász local lemma without slack

Is there a deterministic NC algorithm that, for every instance in the variable setting satisfying the symmetric local lemma condition $e p (d + 1) \le 1$, finds an assignment avoiding all bad events? Known deterministic parallel algorithms need slack in this condition, such as $e p (d+1)^{1+\epsilon} \le 1$.

Let $X_1, \dots, X_m$ be independent random variables, each uniform on an explicitly given finite set, and let $A_1, \dots, A_N$ be events, each determined by a set $\mathrm{vbl}(A_i)$ of the variables and given by its truth table on the assignments of $\mathrm{vbl}(A_i)$. Two events are adjacent if their variable sets intersect; let $d$ be the maximum number of events adjacent to a single event and $p = \max_i \Pr[A_i]$. The [symmetric local lemma](../../../../Combinatorics/probabilistic-combinatorics/lovasz-local-lemma-symmetric-finite.md) guarantees an assignment avoiding every $A_i$ when

$$
e \, p \, (d + 1) \le 1 .
$$

The question asks whether there is a deterministic algorithm that, on every such instance, computes an assignment avoiding all $A_i$ using polynomially many processors and time polylogarithmic in the input size (that is, an NC algorithm), with no slack in the condition.

## What would settle it

A deterministic NC algorithm under exactly this condition, or under the more general Shearer criterion, would answer the question positively. A negative answer would need evidence that removing the slack makes the search problem hard for deterministic parallel computation.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. The [Moser-Tardos algorithm](../moser-tardos-algorithm.md) finds such an assignment in randomized polynomial time under the general condition, and its [parallel version](../parallel-moser-tardos.md) runs in $O(\log N)$ rounds with high probability when the condition holds with a factor $1 - \epsilon$ of slack. Chandrasekaran, Goyal and Haeupler give deterministic sequential and parallel algorithms under the condition with exponent $1 + \epsilon$ in place of $1$, in time polynomial for each fixed $\epsilon$; Harris extends the deterministic algorithms to a slackened form of the Shearer criterion and to more general bad events, with parallel versions.

## Depends on

- [Symmetric Lovász Local Lemma](../../../../Combinatorics/probabilistic-combinatorics/lovasz-local-lemma-symmetric-finite.md)

## Proof depends on

None.

## Sources

- R. A. Moser, G. Tardos, "A constructive proof of the general Lovász Local Lemma", Journal of the ACM 57(2) (2010), arXiv:0903.0544.
- K. Chandrasekaran, N. Goyal, B. Haeupler, "Deterministic Algorithms for the Lovász Local Lemma", SODA 2010; SIAM Journal on Computing 42(6) (2013), arXiv:0908.0375.
- D. G. Harris, "Deterministic algorithms for the Lovász Local Lemma: simpler, more general, and more parallel", arXiv:1909.08065v2.
