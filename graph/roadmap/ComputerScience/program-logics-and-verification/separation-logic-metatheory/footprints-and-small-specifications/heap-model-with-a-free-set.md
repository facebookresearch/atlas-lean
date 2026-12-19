# The heap model with a free set

A model of heaps and variable stacks in which the set of free locations is itself a piece of resource, so that allocation
and deallocation must own it.

**Definition.** Fix sets $L$ of locations, $\mathit{Var}$ of variables and $\mathit{Val}$ of values, with $L \subseteq \mathit{Val}$. The states of the *heap
model with a free set* are built from the unit $u$, cells $l \mapsto v$ with $l \in L$ and $v \in \mathit{Val}$, variable cells
$x \mapsto v$ with $x \in \mathit{Var}$ and $v \in \mathit{Val}$, and free sets $F \subseteq L$, by a partial, associative and
commutative combination $\bullet$ with unit $u$, which the source takes to be a
[separation algebra](../abstract-separation-logic/separation-algebras.md). A combination $h \bullet h'$ is defined exactly when no location and no
variable has a cell in both $h$ and $h'$, at most one free set occurs in the result, and that free set contains no location
that has a cell in the result. Write $\mathrm{loc}(h)$ and $\mathrm{var}(h)$ for the locations and variables that have cells in
$h$. Let $P(\text{states})^\top$ be the set of sets of states with an extra greatest element $\top$, standing for a fault. For a
variable $x$, *allocation* and *deallocation* are the functions from states to $P(\text{states})^\top$ given by

$$\mathrm{new}[x](h) = \begin{cases} \{h' \bullet x \mapsto l \bullet l \mapsto w \bullet F \setminus \{l\} : w \in \mathit{Val},\ l \in F\} & \text{if } h = h' \bullet x \mapsto v \bullet F,\\ \top & \text{otherwise,}\end{cases}$$

$$\mathrm{dispose}[x](h) = \begin{cases} \{h' \bullet x \mapsto l \bullet F \cup \{l\}\} & \text{if } h = h' \bullet x \mapsto l \bullet l \mapsto v \bullet F,\\ \top & \text{otherwise,}\end{cases}$$

where $F$ ranges over free sets.

## Depends on

- [Separation algebras](../abstract-separation-logic/separation-algebras.md)

## Proof depends on

None.

## Sources

- M. Raza and P. Gardner, "Footprints in local reasoning", *Logical Methods in Computer Science* 5(2:4), 2009, <https://doi.org/10.2168/LMCS-5(2:4)2009>, arXiv:0903.1032v2 <https://arxiv.org/abs/0903.1032v2>, read in this version, which carries the journal's header and pagination: §6.1, Example 6.1, pp. 20–21.
