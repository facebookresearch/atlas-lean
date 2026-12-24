# Interleaving semantics for finite-state threads with reentrant locks

Let $L$ be a finite set of locks. Each of two threads is given by a finite directed control graph with a designated initial vertex. Each edge is labeled either internal, $\operatorname{acq}(a)$, or $\operatorname{rel}(a)$, where $a\in L$. A configuration records a current vertex and a count function $H_i:L\to\mathbb N_0$ for each thread $i\in\{1,2\}$, where $\mathbb N_0=\{0,1,2,\ldots\}$. The initial configuration uses the designated vertices and zero counts. At each step one thread traverses an outgoing edge. An internal edge leaves every count unchanged. An acquisition by thread $i$ is enabled if $H_i(a)>0$ or both counts for $a$ are zero, and increases $H_i(a)$ by one. A release by thread $i$ is enabled if $H_i(a)>0$ and decreases $H_i(a)$ by one. No step changes the other thread's vertex or counts, or the acting thread's counts for locks not named by the edge.

## Depends on

None.

## Proof depends on

None.

## Sources

- Rémi Bonnet, Rohit Chadha, P. Madhusudan, and Mahesh Viswanathan, "Reachability under Contextual Locking", Logical Methods in Computer Science 9(3), Article 21 (2013), doi:10.2168/LMCS-9(3:21)2013, arXiv:1308.2349v3, Section 4, pp. 12–13, reentrant transition semantics restricted to threads with no stack operations.
