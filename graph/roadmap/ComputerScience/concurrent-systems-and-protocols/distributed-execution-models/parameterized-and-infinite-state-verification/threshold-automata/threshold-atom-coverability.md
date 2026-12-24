# Coverability in a threshold-automaton atom gadget

Let $x=(x_1,\ldots,x_n)$ and $y=(y_1,\ldots,y_m)$ be disjoint tuples of distinct variables over $\mathbb N=\{0,1,\ldots\}$. Let $A(x,y)$ be either $x_j\mid y_k$, with $1\le j\le n$ and $1\le k\le m$, or $f(x,y)\bowtie g(x,y)$, where $f,g$ are affine polynomials with non-negative integer coefficients and $\bowtie\in\{<,\le,=,\ge,>\}$. Here $a\mid b$ means $aq=b$ for some $q\in\mathbb N$.

For $X\in\mathbb N^n$, use three distinct locations $a_A,b_A,c_A$, a shared counter $v_A$, and unrestricted natural-number parameters $t=(t_1,\ldots,t_m)$ and $z$, with an additional parameter $d_A$ in the divisibility case. The two unguarded rules from $a_A$ to $b_A$ respectively increment $v_A$ by one and leave it unchanged. The only other rule goes from $b_A$ to $c_A$, leaves the counter unchanged, and has guard $v_A=X_jd_A\land v_A=t_k$ in the divisibility case or $v_A=f(X,t)\land v_A\bowtie g(X,t)$ in the comparison case. Each firing moves one process from its source, requires a process there and a true guard, and leaves the parameters fixed.

For every $Y\in\mathbb N^m$, $A(X,Y)$ is true if and only if there is a choice of the parameters with $t=Y$ and $z>0$ for which a finite run from $z$ processes at $a_A$, no processes elsewhere, and $v_A=0$ puts a process at $c_A$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. R. Balasubramanian, "Coefficient Synthesis for Threshold Automata", ATVA (2022), doi:10.1007/978-3-031-19135-0_9; extended version arXiv:2304.08917v3, Section 3.2.1, Figures 3–4 and Lemma 3.7, pp. 9–10.
