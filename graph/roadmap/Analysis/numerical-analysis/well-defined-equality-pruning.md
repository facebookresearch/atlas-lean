# Well-defined equality pruning on bounded boxes

Fix a finite set $E\subset\mathbb R$ of representable endpoints and a positive rational $\delta$. For each real-valued function $f:D_f\to\mathbb R$ in a collection $F$, where $D_f\subseteq\mathbb R^{n_f}$ and $n_f\ge1$, use nonempty boxes $B=\prod_{s=1}^{n_f}[a_s,b_s]\subseteq D_f$ with $a_s,b_s\in E$ and $a_s\le b_s$. Write $w(B)=\max_{1\le s\le n_f}(b_s-a_s)$ and $w([a,b])=b-a$. Fix a $\delta$-regular interval extension of each $f$: this is a partial map $J_f$ from such boxes to closed intervals with endpoints in $E$, such that $f(B)\subseteq J_f(B)$ wherever $J_f(B)$ is defined, and for each $f$ there is a constant $c_f\ge0$ with $w(J_f(B))\le\max\{c_fw(B),\delta\}$ on its domain. A partial equality pruning operator takes an input $(B,f)$ and returns either the empty set or a box of the same dimension and endpoint type. It is well-defined relative to these extensions if, at every input where the operator is defined, its output $P$ satisfies all three conditions: $P\subseteq B$; if $P\ne\varnothing$, then $J_f(P)$ is defined and contains $0$; and every $x\in B$ with $f(x)=0$ lies in $P$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sicun Gao, Jeremy Avigad, and Edmund M. Clarke, "δ-Complete Decision Procedures for Satisfiability over the Reals", LNAI 7364 (2012), §4.1, Definitions 4.1–4.4, PDF pp. 9–11. http://www.cs.cmu.edu/~sicung/papers/cade2012.pdf
