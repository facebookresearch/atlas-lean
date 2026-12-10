# Moran model with successive neutral mutations

Fix integers $N \ge 1$ and $m \ge 1$ and mutation rates $u_1, \dots, u_m > 0$. A population of $N$ individuals
evolves by the Moran model: each individual lives for an exponentially distributed time with mean $1$, and is then
replaced by a new individual whose parent is chosen uniformly at random from the $N$ individuals of the
population, the one being replaced included. Each individual has a type $j \in \{0, 1, \dots, m\}$. At time $0$
all individuals have type $0$; each new individual has the type of its parent; and during its lifetime an
individual of type $j - 1$ mutates to type $j$ at rate $u_j$, for $1 \le j \le m$.

## Remarks

Durrett, Schmidt and Schweinsberg introduce this model as a model of a collection of $N$ cells in which cancer
occurs when one cell has accumulated $m$ mutations, with types clonally inherited and mutations occurring during
the lifetimes of individuals rather than at replacement events; $\tau_1$ has the exponential distribution with
rate $Nu_1$ (Section 1). Schweinsberg's model is the case $u_1 = \dots = u_m = \mu$, in which each individual
independently experiences mutations at the times of a Poisson process of rate $\mu$, a type $j$ individual being
one with $j$ mutations (Section 1). In both, the types do not affect the lifetimes or the choice of parents, and
results are stated as $N \to \infty$ with the mutation rates depending on $N$.

## Related topics

- [Type Count](type-count.md): the number $X_j(t)$ of individuals of type $j$ at time $t$.
- [Waiting Time](waiting-time.md): the first appearance time $\tau_m = \inf\{t \ge 0 : X_m(t) > 0\}$ of type $m$.

## Sources

- R. Durrett, D. Schmidt and J. Schweinsberg, "A waiting time problem arising from the study of multi-stage
  carcinogenesis", *Ann. Appl. Probab.* 19 (2009), 676–718, <https://doi.org/10.1214/08-AAP559>, Section 1 (the
  model, $X_j(t)$ and $\tau_m$), read in the electronic reprint of the published article, arXiv:0707.2057v3,
  which differs from it only in pagination and typographic detail.
- J. Schweinsberg, "The waiting time for $m$ mutations", *Electron. J. Probab.* 13 (2008), paper no. 52,
  1442–1478, <https://doi.org/10.1214/EJP.v13-540>, Section 1, pp. 1443–1444 (the model with equal mutation
  rates $\mu$).
