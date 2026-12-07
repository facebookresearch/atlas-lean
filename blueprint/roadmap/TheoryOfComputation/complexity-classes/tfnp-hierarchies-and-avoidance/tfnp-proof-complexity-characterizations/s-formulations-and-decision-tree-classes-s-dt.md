# S-formulations and decision-tree classes S^dt

This page defines decision-tree reductions between total query search problems, called formulations, and their cost. It then uses them to define the query (black-box) versions of the classical subclasses of TFNP from their canonical problems.

Total search problems are as in [Total query search problems and TFNP^dt](total-query-search-problems-and-tfnp-dt.md). A problem $R\subseteq\{0,1\}^n\times O$ has $O$ finite, and every input $x$ has some $o$ with $(x,o)\in R$. For a sequence $R=(R_n)$, the index $n$ is the input length. The decision-tree depth of a function $h$ on $\{0,1\}^n$ is the least depth of a decision tree that computes $h$ by bit queries. When $S=(S_m)$ is a sequence of problems, $S^{dt}(R_n)$ is the minimum of $S_m^{dt}(R_n)$ over all $m$, and $\mathrm{poly}(\log n)$ means a quantity bounded by a polynomial in $\log n$.

The canonical problems, as the source defines them, are the following. **SINK-OF-DAG** is posed on the $[n]\times[n]$ grid with distinguished node $(1,1)$. It gives each node $u=(i,j)$ a successor $s_u\in[n]\cup\{\mathrm{null}\}$, which names node $(i+1,s_u)$ on the next row. A node is active if $s_u\neq\mathrm{null}$. A proper sink is an inactive node that is the successor of an active node. The solutions are $(1,1)$ if it is inactive, an active node $(n,j)$, and an active node $(i,j)$ with $i\le n-1$ whose successor is a proper sink.

**SINK-OF-POTENTIAL-LINE** also gives each node of rows $2,\dots,n$ a predecessor $p_u\in[n]\cup\{\mathrm{null}\}$. A node $(i,j)$ with $i\le n-1$ is active if $s_{(i,j)}=k\neq\mathrm{null}$ and $p_{(i+1,k)}=j$. A node on row $n$ is active if its successor is not null. The solutions are $(1,1)$ if it is inactive, an active node $(n,j)$, and a proper sink.

**END-OF-POTENTIAL-LINE** adds as a solution any proper source $(i,j)\neq(1,1)$. A proper source is an active node with $i=1$, or with $1<i<n$ and no active node that has it as successor. **UNIQUE-EOPL** adds as a solution two active nodes $(i,j)$ and $(i,j')$ with $j\neq j'$.

**PIGEON**, **SINK-OF-LINE** and **END-OF-LINE** are the query versions of three principles. PIGEON asks for a collision of a map from $[n+1]$ to $[n]$. SINK-OF-LINE says that a directed graph with a node of outdegree greater than indegree has a node of outdegree less than indegree. END-OF-LINE says that a directed graph with a node of outdegree different from indegree has another such node. Their inputs give the values of the map, or each node's successor and predecessor.

**Definition.** For total search problems $R\subseteq\{0,1\}^n\times O$ and $S\subseteq\{0,1\}^m\times O'$, an **$S$-formulation** of $R$ consists of functions $f_i:\{0,1\}^n\to\{0,1\}$ ($i\in[m]$) and $g_o:\{0,1\}^n\to O$ ($o\in O'$) such that for every input $x$ and every $o\in O'$, whenever $(f(x),o)\in S$, then $(x,g_o(x))\in R$, where $f(x)=(f_1(x),\dots,f_m(x))$. Its depth $d$ is the maximum decision-tree depth of the $f_i$ and $g_o$, its complexity is $\log m+d$, and $S^{dt}(R)$ is the least complexity. For a canonical problem $S$, $S^{dt}=\{R:S^{dt}(R_n)=\mathrm{poly}(\log n)\}$. With the grid-encoded canonical problems PIGEON, SINK-OF-LINE, END-OF-LINE, SINK-OF-DAG, SINK-OF-POTENTIAL-LINE, END-OF-POTENTIAL-LINE and UNIQUE-EOPL (the last adds as a solution two active nodes in the same row) one obtains $\mathsf{PPP}^{dt}$, $\mathsf{PPADS}^{dt}$, $\mathsf{PPAD}^{dt}$, $\mathsf{PLS}^{dt}$, $\mathsf{SOPL}^{dt}$, $\mathsf{EOPL}^{dt}$, $\mathsf{UEOPL}^{dt}$.

## Depends on

- [Total query search problems and TFNP^dt](total-query-search-problems-and-tfnp-dt.md)

## Proof depends on

None.

## Sources

- Mika Göös, Alexandros Hollender, Siddhartha Jain, Gilbert Maystre, William Pires, Robert Robere and Ran Tao, "Separations in Proof Complexity and TFNP", FOCS (2022) and Journal of the ACM 71(4) (2024), arXiv:2205.02168. Section 2, subsection "Reductions and formulations": the definition of an $S$-formulation and the class definitions after it.
