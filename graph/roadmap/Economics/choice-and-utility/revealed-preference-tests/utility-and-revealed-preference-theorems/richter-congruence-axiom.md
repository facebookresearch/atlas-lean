# Richter: the congruence axiom characterizes rational choice

Richter proved that on any family of budgets, a choice correspondence comes from maximizing a complete preorder exactly when indirect revealed preference never contradicts an observed choice.

**Setting.** Let $X$ be a nonempty set, $\mathcal{B}$ a nonempty family of nonempty subsets of $X$, and $h$ a choice correspondence with $\emptyset \ne h(B) \subseteq B$ for $B \in \mathcal{B}$. Write $xVy$ if $x \in h(B)$ and $y \in B$ for some $B \in \mathcal{B}$, and let $W$ be the reflexive-transitive closure of $V$ (an alternative that is never chosen need not be related to itself by the transitive closure alone). The correspondence satisfies the *congruence axiom* if $xWy$, $y \in h(B)$ and $x \in B$ imply $x \in h(B)$.

**Theorem (Richter 1966).** There is a complete preorder $\succsim$ on $X$ with

$$
h(B) = \{x \in B : x \succsim y \text{ for all } y \in B\} \quad \text{for every } B \in \mathcal{B}
$$

if and only if $h$ satisfies the congruence axiom.

**Remarks.** Necessity is immediate since $W \subseteq {\succsim}$. Sufficiency extends the preorder $W$ to a complete preorder that keeps its strict part, using the axiom of choice when $X$ is infinite; congruence guarantees that no chosen element is strictly below an unchosen one.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Richter, M. K. (1966). Revealed preference theory. Econometrica 34.](https://doi.org/10.2307/1909773)
