# Diagonal affine reachability reduces to coverability with twice as many counters

Let $d\ge 1$, and let $V$ be an affine integer vector addition system with a finite set $Q$ of control states and finitely many transitions. Each transition $(r,A,b,s)$ has $r,s\in Q$, a diagonal integer $d\times d$ matrix $A$, and $b\in\mathbb Z^d$. From $r(x)$ it leads to $s(Ax+b)$ for every $x\in\mathbb Z^d$. Let $V^{\pm}$ have the same control states and replace each transition $(r,A,b,s)$ by $(r,\operatorname{diag}(A,A),(b,-b),s)$, where the matrix has two diagonal blocks equal to $A$ and zero off-diagonal blocks, and the vector is formed by concatenation. For any $p,q\in Q$ and $u,v\in\mathbb Z^d$, there is a run in $V$ from $p(u)$ to $q(v)$ if and only if there is a run in $V^{\pm}$ from $p(u,-u)$ to $q(z)$ for some $z\in\mathbb Z^{2d}$ with $z_i\ge (v,-v)_i$ for every $1\le i\le 2d$. Runs are finite sequences of steps and may have length zero.

## Depends on

- [Transition](transition.md)
- [Configuration](configuration.md)
- [Step](step.md)
- [Reachable](reachable.md)

## Proof depends on

None.

## Sources

- Christoph Haase and Simon Halfon, *Integer Vector Addition Systems with States*, Reachability Problems (RP 2014), LNCS 8762, 2014, doi:10.1007/978-3-319-11439-2_9, arXiv:1406.2590v2, Section 2, proof of Lemma 2, pp. 5–6; Appendix A.2, proof of Lemma 15, p. 15.
