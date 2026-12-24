# Coverability in a disjunction of threshold-automaton chains

Let $n,m\in\mathbb N=\{0,1,\ldots\}$ and let $x=(x_1,\ldots,x_n)$ and $y=(y_1,\ldots,y_m)$ be disjoint tuples of distinct natural-number variables. Let $\Phi(x,y)=\bigvee_{i=1}^h\bigwedge_{j=1}^{r_i}A_{i,j}(x,y)$, where $h\ge1$ and each $r_i\ge1$. Within each conjunction the atoms are distinct and enumerated in chain order. An atom is either $x_u\mid y_k$, with $1\le u\le n$ and $1\le k\le m$, or $f(x,y)\bowtie g(x,y)$, where $f,g$ are affine polynomials with non-negative integer coefficients and $\bowtie\in\{<,\le,=,\ge,>\}$. Divisibility $a\mid b$ means $aq=b$ for some $q\in\mathbb N$.

Fix $X\in\mathbb N^n$. Use common natural-number parameters $t=(t_1,\ldots,t_m)$ and $z$, with $z$ specifying the population, and a distinct additional natural-number parameter $d_A$ for each divisibility atom $A$, shared by all its copies. For every $1\le i\le h$ and $1\le j\le r_i$, use three fresh locations $a_{i,j},b_{i,j},c_{i,j}$ and a fresh shared natural-number counter $v_{i,j}$. Two unguarded rules from $a_{i,j}$ to $b_{i,j}$ respectively increment $v_{i,j}$ by one and leave it unchanged. The rule from $b_{i,j}$ to $c_{i,j}$ changes no counter and has guard $v_{i,j}=X_ud_{A_{i,j}}\land v_{i,j}=t_k$ for $A_{i,j}=x_u\mid y_k$, or $v_{i,j}=f(X,t)\land v_{i,j}\bowtie g(X,t)$ for $A_{i,j}=f(x,y)\bowtie g(x,y)$. For every $1\le i\le h$ and $1\le j<r_i$, an unguarded rule from $c_{i,j}$ to $a_{i,j+1}$ changes no counter. Thus chain $i$ starts at $a_{i,1}$ and ends at $c_{i,r_i}$. Every rule changes no counter other than the single counter it is stated to increment; in particular, the rule from $a_{i,j}$ to $b_{i,j}$ that increments $v_{i,j}$ changes no other counter, and the other rule from $a_{i,j}$ to $b_{i,j}$ changes no counter.

Add two distinct fresh locations $a,c$ and, for each $1\le i\le h$, add rules $a\to a_{i,1}$ and $c_{i,r_i}\to c$, both unguarded and changing no counter. There are no other rules. Each firing requires a process at its source and a true guard, moves one process to the destination, and leaves the parameters fixed. Initially all $z$ processes are at $a$ and all counters are zero.

For every $Y\in\mathbb N^m$, $\Phi(X,Y)$ is true if and only if some initial configuration with $t=Y$ admits a finite run that puts a process at $c$. The remaining parameters, including $z$, may take any natural-number values.

## Depends on

None.

## Proof depends on

- [Coverability in a chain of threshold-automaton atom gadgets](threshold-conjunction-coverability.md)

## Sources

- A. R. Balasubramanian, "Coefficient Synthesis for Threshold Automata", ATVA (2022), doi:10.1007/978-3-031-19135-0_9; extended version arXiv:2304.08917v3, Section 3.2.3, Lemma 3.11 and Figure 6, pp. 12–13.
