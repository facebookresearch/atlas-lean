# Path-independent choice function

A choice function is path independent when splitting a menu, choosing from the pieces, and then choosing among the winners always yields the same choice as choosing from the whole menu at once.

**Setting.** Let $X$ be a nonempty set and $\mathcal{A}$ the family of nonempty finite subsets of $X$. A *choice function* is a map $C \colon \mathcal{A} \to \mathcal{A}$ with $C(A) \subseteq A$ for every $A \in \mathcal{A}$; in particular $C(A) \ne \emptyset$.

**Definition (Path independence).** The choice function $C$ is *path independent* if for all $A, B \in \mathcal{A}$

$$
C(A \cup B) = C\bigl(C(A) \cup C(B)\bigr).
$$

**Remarks.** Taking $B = A$ gives $C(C(A)) = C(A)$. By induction the identity extends to any finite cover of a menu. Choosing the maximal elements of a fixed linear order is path independent, and so is choosing the union of the maximal elements of finitely many linear orders.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Plott, C. R. (1973). Path independence, rationality, and social choice. Econometrica 41, 1075.](https://doi.org/10.2307/1914037)
