# Weak near-unanimity polymorphisms

Let $(\mathbb A,\mathbb B)$ be a finite promise template and $k\ge 3$. A polymorphism $f:\mathbb A^k\to\mathbb B$ is **weak near-unanimity** (WNU) if, for all $x,y\in A$,

$$
f(y,x,\ldots,x)=f(x,y,x,\ldots,x)=\cdots=f(x,\ldots,x,y).
$$

The requirement is that moving the single exceptional entry $y$ does not change the output in $B$. It does not prescribe that output or impose a separate idempotence identity.

## Depends on

- [The polymorphism minion of a promise template](../polymorphism-minion-of-a-promise-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” arXiv:2504.04639v4 (25 May 2026; listed among the accepted papers of FOCS 2025), §2 (Minions) and Theorem 1.2(2) in §3.
