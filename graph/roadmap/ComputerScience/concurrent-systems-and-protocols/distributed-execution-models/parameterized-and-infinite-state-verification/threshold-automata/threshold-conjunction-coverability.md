# Coverability in a chain of threshold-automaton atom gadgets

Let $n,m\in\mathbb N=\{0,1,\ldots\}$ and let $x=(x_1,\ldots,x_n)$ and $y=(y_1,\ldots,y_m)$ be disjoint tuples of distinct natural-number variables. Let $A_1,\ldots,A_r$ be an ordered list of distinct atoms, with $r\ge1$. Each atom is either $x_u\mid y_k$, with $1\le u\le n$ and $1\le k\le m$, or $f(x,y)\bowtie g(x,y)$, where $f,g$ are affine polynomials with non-negative integer coefficients and $\bowtie\in\{<,\le,=,\ge,>\}$. Divisibility $a\mid b$ means $aq=b$ for some $q\in\mathbb N$.

Fix $X\in\mathbb N^n$. Use common natural-number parameters $t=(t_1,\ldots,t_m)$ and $z$, with $z$ specifying the population. Give each atom $A_j$ three locations $a_j,b_j,c_j$ and a shared natural-number counter $v_j$, all locations and counters distinct across gadgets and within each gadget. Give each divisibility atom a distinct additional natural-number parameter $d_j$. For $1\le j\le r$, two unguarded rules from $a_j$ to $b_j$ respectively increment $v_j$ by one and leave it unchanged. The rule from $b_j$ to $c_j$ changes no counter and has guard $v_j=X_ud_j\land v_j=t_k$ for $A_j=x_u\mid y_k$, or $v_j=f(X,t)\land v_j\bowtie g(X,t)$ for $A_j=f(x,y)\bowtie g(x,y)$. Each internal rule leaves every other gadget's counter unchanged. For $1\le j<r$, add an unguarded rule from $c_j$ to $a_{j+1}$ that changes no counter. There are no other rules. Each firing requires a process at its source and a true guard, moves one process to the destination, and leaves the parameters fixed.

For every $Y\in\mathbb N^m$, all the atoms $A_j(X,Y)$ are true if and only if some choice of the parameters with $t=Y$ and $z>0$ allows a finite run to put a process at $c_r$, starting with all $z$ processes at $a_1$ and all counters zero.

## Depends on

None.

## Proof depends on

- [Coverability in a threshold-automaton atom gadget](threshold-atom-coverability.md)

## Sources

- A. R. Balasubramanian, "Coefficient Synthesis for Threshold Automata", ATVA (2022), doi:10.1007/978-3-031-19135-0_9; extended version arXiv:2304.08917v3, Section 3.2.2, Figure 5 and Lemma 3.10, pp. 10–12.
