# Independence of observability-matrix states

This page concerns the new states that the observability matrix defines for a strongly connected linear compartmental model with a leak whose only output is the first compartment. It asks whether these states are linearly independent, so that they form a genuine change of variables.

**Setting.** A linear compartmental model $\bar x'=A\bar x$, $y=x_1$ has states $\bar x=(x_1,\dots,x_n)$, one per compartment, and an $n\times n$ matrix $A=(a_{ij})$ of parameters. Its directed graph has the compartments $1,\dots,n$ as vertices and an edge $j\to i$ for each direct flow from compartment $j$ to compartment $i$, whose rate is $a_{ij}$. A *leak* is a compartment $i$ from which material leaves the system at a rate $a_{0i}$, which enters the diagonal entry $a_{ii}$. The graph is *strongly connected* if a directed path leads from every compartment to every other.

For $k\ge 1$, $p^{(k)}_{1j}$ is the sum over all directed paths of length $k$ from compartment $j$ to compartment $1$ of the products of the corresponding entries of $A$: $p^{(k)}_{1j}=\sum a_{1i_1}a_{i_1i_2}\cdots a_{i_{k-1}j}$ over all $i_1,\dots,i_{k-1}\in\{1,\dots,n\}$, which is the $(1,j)$ entry of $A^k$. $C=(1,0,\dots,0)$ is the row with $y=C\bar x$. The states $X_1=x_1$ and $X_i=\sum_{j=1}^n p^{(i-1)}_{1j}x_j$ for $i=2,\dots,n$ satisfy $\bar X=P\bar x$, with $P$ the observability matrix with rows $C,CA,\dots,CA^{n-1}$.

**Theorem.** Let $\bar x'=A\bar x$, $y=x_1$, where the directed graph of $A$ is strongly connected and has at least one leak, and let $X_1,\dots,X_n$ be as above. Then the $X_i$ are linearly independent.

## Sources

- N. Meshkat, A. Ovchinnikov, T. Scanlon, "Algorithm to find new identifiable reparametrizations of parametric rational ODE models", *IEEE Transactions on Automatic Control* 70(10) (2025), 6688–6703, Corollary 1 (Section V), <https://doi.org/10.1109/tac.2025.3565058> (preprint arXiv:2310.03057).
