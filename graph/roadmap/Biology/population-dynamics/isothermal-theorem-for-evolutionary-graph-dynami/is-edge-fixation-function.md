# Absorption equations of the Moran process with edge sampling

For a real $N \times N$
matrix $W$, a real $r$ and a function $\varphi$ on the sets of vertices, $\varphi(\emptyset) = 0$,
$\varphi(V) = 1$ and, for every other set $S$,
$\varphi(S) = \sum_{i,j} (f_i w_{ij} / \sum_{k,l} f_k w_{kl}) \, \varphi(S \text{ after } i
\text{ replaces } j)$,
where $f_i = r$ for $i \in S$ and $f_i = 1$ otherwise, "$i$ replaces $j$" gives $j$ the type of
$i$, and $x / 0$ is read as $0$. When the entries of $W$ are nonnegative, one of them is positive
and $r > 0$, the weights are the probabilities of one step of the process in which an edge
$(i, j)$ is chosen with probability proportional to $f_i w_{ij}$ and $j$ takes the type of $i$.

## Sources

- introduced here, for the generalized Moran process of B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, Section 3 (the version read: the Supplementary Information file of the published article), which is stated there for directed graphs with nonnegative edge weights and $r > 0$.
