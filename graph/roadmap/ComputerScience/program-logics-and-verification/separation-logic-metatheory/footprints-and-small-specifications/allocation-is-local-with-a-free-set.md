# Allocation satisfies the locality condition in the heap model with a free set

Adding resource to a state before allocating only adds that resource to every outcome, in the heap model where allocation
owns the free set.

**Lemma.** In [the heap model with a free set](heap-model-with-a-free-set.md), let $x$ be a variable. For all states $h$ and
$h'$ such that $h' \bullet h$ is defined,

$$\mathrm{new}[x](h' \bullet h) \sqsubseteq \{h'\} \ast \mathrm{new}[x](h),$$

with the order $\sqsubseteq$ and the product $\ast$ on sets of states and $\top$ as for [local actions](../abstract-separation-logic/local-actions.md).

## Depends on

- [The heap model with a free set](heap-model-with-a-free-set.md)
- [Local actions](../abstract-separation-logic/local-actions.md)

## Proof depends on

None.

## Expansion

- If $h$ is not of the form $h'' \bullet x \mapsto v \bullet F$ for a free set $F$, then $\mathrm{new}[x](h) = \top$, and the
  right side is $\top$ (Raza and Gardner, 2009, arXiv:0903.1032v2, §6.1, proof of Lemma 6.2, p. 21).
- Otherwise $h' \bullet h = (h' \bullet h'') \bullet x \mapsto v \bullet F$, so $\mathrm{new}[x](h' \bullet h)$ is the set of states
  $h' \bullet h'' \bullet x \mapsto l \bullet l \mapsto w \bullet F \setminus \{l\}$ with $w \in \mathit{Val}$ and $l \in F$, which
  is $\{h'\} \ast \mathrm{new}[x](h)$ (Raza and Gardner, 2009, arXiv:0903.1032v2, §6.1, proof of Lemma 6.2, p. 21).

## Sources

- M. Raza and P. Gardner, "Footprints in local reasoning", *Logical Methods in Computer Science* 5(2:4), 2009, <https://doi.org/10.2168/LMCS-5(2:4)2009>, arXiv:0903.1032v2 <https://arxiv.org/abs/0903.1032v2>, read in this version, which carries the journal's header and pagination: §6.1, Lemma 6.2, the case of allocation, which its proof writes out, p. 21.
