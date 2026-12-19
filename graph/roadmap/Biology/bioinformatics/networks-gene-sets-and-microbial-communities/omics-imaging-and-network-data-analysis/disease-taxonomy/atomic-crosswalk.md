# A crosswalk on atomic categories

Let $I$ be a finite set of old atomic reporting categories, let $K$ be a set of new categories in which equality is decidable, and let $A$ be an additive commutative monoid of masses (for whole counts of episodes, $A=\mathbb N$). For a map $f:I\to K$ and an old histogram $n:I\to A$, the **coarse histogram** $T_f n:K\to A$ is the whole count along the graph of $f$: the entire mass $n(i)$ of each old atom $i$ is counted in every new category related to $i$, and the graph relates $i$ to $f(i)$ alone. Thus

$$
(T_f n)(k)=\sum_{i\in I:\, f(i)=k}n(i)\qquad(k\in K).
$$

The sum runs over the finite set of old atoms that $f$ sends to $k$. When no atom is sent to $k$ that set is empty and $(T_f n)(k)=0$.

In this folder $f$ is read off a candidate crosswalk, a [relation](../../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md) $M\subseteq I\times K$ between the atoms of two named releases in which every old atom $i$ has exactly one target; $f(i)$ is that target.

## Example

In an invented old release with atoms $p,q,s$ let $M=\{(p,u),(q,v),(s,u)\}$. The new histogram is $(n_p+n_s,n_q)$ in the order $u,v$. Suppose old concept $B$ contains precisely atoms $q$ and $s$. Its old subtotal is $n_q+n_s$, whereas the new $v$ reports $n_q$ alone.

## Sources

- Lehman, Leighton and Meyer, [*Mathematics for Computer Science*, Fall 2010, §7.2.1](https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/93cad640cf3ed0b23ef70688f452d4d5_MIT6_042JF10_notes.pdf): functions and total relations, in the bipartite graph of a relation.
