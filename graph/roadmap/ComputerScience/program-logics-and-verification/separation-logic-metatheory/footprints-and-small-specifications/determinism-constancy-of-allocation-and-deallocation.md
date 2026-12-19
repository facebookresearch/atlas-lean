# Determinism constancy of allocation and deallocation in the stack-and-heap model

In the stack-and-heap model, allocation frames its outcomes exactly but deallocation does not.

**Lemma.** Let $H_1$ be the *stack-and-heap model*: fix a nonempty set $L$ of locations, a set $\mathit{Var}$ of variables and a set $\mathit{Val}$
of values containing $L$; its states are the finite partial functions from $L \cup \mathit{Var}$ to $\mathit{Val}$, the combination
$h \bullet h'$ is the union of $h$ and $h'$ when their domains are disjoint and is undefined otherwise, and the unit is the
function with empty domain. Write $\mathrm{loc}(h)$ for the locations in the domain of $h$, $x \mapsto v$ and $l \mapsto v$ for
one-point functions, and for a variable $x$ let

$$\mathrm{new}[x](h) = \begin{cases} \{h' \bullet x \mapsto l \bullet l \mapsto w : w \in \mathit{Val},\ l \in L \setminus \mathrm{loc}(h')\} & \text{if } h = h' \bullet x \mapsto v,\\ \top & \text{otherwise,}\end{cases} \qquad \mathrm{dispose}[x](h) = \begin{cases} \{h' \bullet x \mapsto l\} & \text{if } h = h' \bullet x \mapsto l \bullet l \mapsto v,\\ \top & \text{otherwise.}\end{cases}$$

With $\sqsubseteq$, $\ast$ and $\top$ as for [local actions](../abstract-separation-logic/local-actions.md), extend a
function $f$ from states to $P(\text{states})^\top$ to sets of states by taking the join of its values, so that $f(\emptyset) =
\emptyset$, and say that $f$ has *determinism constancy* if $f(\{h'\} \ast \{h\}) = \{h'\} \ast f(h)$ for every state $h$ with
$f(h) \neq \top$ and every state $h'$. Then

1. $\mathrm{new}[x]$ has determinism constancy in $H_1$;
2. $\mathrm{dispose}[x]$ does not have determinism constancy in $H_1$.

## Depends on

- [Local actions](../abstract-separation-logic/local-actions.md)

## Proof depends on

None.

## Expansion

- For part 2, take $h = x \mapsto l \bullet l \mapsto w$ and $h' = l \mapsto v$: then $h' \bullet h$ is undefined, so
  $\mathrm{dispose}[x](\{h'\} \ast \{h\}) = \mathrm{dispose}[x](\emptyset) = \emptyset$, while
  $\{h'\} \ast \mathrm{dispose}[x](h) = \{l \mapsto v \bullet x \mapsto l\}$ (Raza and Gardner, 2009, arXiv:0903.1032v2, §6.3,
  proof of Proposition 6.6, p. 24).
- For $\mathrm{new}[x]$ in $H_1$, a state on which it does not fault has the form $h \bullet x \mapsto v$. If
  $h' \bullet h \bullet x \mapsto v$ is undefined, $h'$ meets $\mathrm{loc}(h)$ or the variables of $h \bullet x \mapsto v$, so
  $\{h'\} \ast \mathrm{new}[x](h \bullet x \mapsto v)$ is empty, as is the left side. If it is defined, both sides equal the set
  of states $h' \bullet h \bullet x \mapsto l \bullet l \mapsto w$ with $w \in \mathit{Val}$ and $l \in L \setminus \mathrm{loc}(h' \bullet
  h)$, since the product with $\{h'\}$ discards the outcomes that allocate a location of $h'$ (Raza and Gardner, 2009,
  arXiv:0903.1032v2, §6.3, proof of Proposition 6.6, pp. 24–25).

## Sources

- M. Raza and P. Gardner, "Footprints in local reasoning", *Logical Methods in Computer Science* 5(2:4), 2009, <https://doi.org/10.2168/LMCS-5(2:4)2009>, arXiv:0903.1032v2 <https://arxiv.org/abs/0903.1032v2>, read in this version, which carries the journal's header and pagination: §2.1, Example 2.8(2), the stack-and-heap model, pp. 5–6; §6.3, Definition 6.3, p. 23, and Proposition 6.6, the cases of allocation and deallocation in the stack-and-heap model, which its proof writes out, pp. 24–25.
