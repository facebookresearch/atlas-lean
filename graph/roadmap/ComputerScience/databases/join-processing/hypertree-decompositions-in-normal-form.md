# Hypertree decompositions in normal form

Let $Q$ be a conjunctive query and $V \subseteq \mathrm{var}(Q)$ a set of its variables.

- A variable $X$ is $[V]$-adjacent to a variable $Y$ if some atom $A \in \mathrm{atoms}(Q)$ satisfies
  $\{X, Y\} \subseteq \mathrm{var}(A) \setminus V$.
- A $[V]$-path from $X$ to $Y$ is a sequence of variables $X = X_0, X_1, \ldots, X_h = Y$ with $h \ge 0$
  in which each $X_i$ is $[V]$-adjacent to $X_{i+1}$.
- A set $W \subseteq \mathrm{var}(Q)$ is $[V]$-connected if any two of its variables are joined by a
  $[V]$-path.
- A $[V]$-component is a maximal nonempty $[V]$-connected subset of $\mathrm{var}(Q) \setminus V$.

A hypertree decomposition $\langle T, \chi, \lambda \rangle$ of $Q$ is in normal form if for every vertex
$r$ of $T$ and every child $s$ of $r$ the following three conditions hold, where a $[\chi(r)]$-component
is written an $r$-component:

1. there is an $r$-component $C_r$ with $\chi(T_s) = C_r \cup (\chi(s) \cap \chi(r))$;
2. $\chi(s) \cap C_r \neq \emptyset$, for the $r$-component $C_r$ of Condition 1;
3. $\mathrm{var}(\lambda(s)) \cap \chi(r) \subseteq \chi(s)$.

Here $T_s$ is the subtree of $T$ rooted at $s$, and $\chi(T_s)$ is the union of the labels $\chi(v)$ over
its vertices $v$. The root has no parent, so the conditions constrain only the children of each vertex.

## Depends on

- [Hypertree decompositions and hypertree width](hypertree-decompositions-and-hypertree-width.md)

## Sources

- G. Gottlob, N. Leone and F. Scarcello, *Hypertree decompositions and tractable queries*, Journal of
  Computer and System Sciences 64(3) (2002), 579–627, <https://doi.org/10.1006/jcss.2001.1809> (not read;
  unverified); read in the authors' manuscript arXiv:cs/9812022v1, <https://arxiv.org/abs/cs/9812022v1>,
  in the numbering of that version: §5.1, the definitions of $[V]$-adjacency, $[V]$-paths,
  $[V]$-connected sets and $[V]$-components, and Definition 5.1.
