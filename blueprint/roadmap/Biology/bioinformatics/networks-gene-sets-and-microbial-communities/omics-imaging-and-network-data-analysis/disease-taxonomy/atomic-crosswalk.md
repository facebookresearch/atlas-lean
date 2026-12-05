# A crosswalk on atomic categories

Let $I$ and $K$ be finite sets of **atomic** reporting categories in two named releases. Each eligible episode contributes to exactly one old atom. A candidate crosswalk is a relation $M\subseteq I\times K$.

It gives an unambiguous whole-count allocation for every old atom precisely when for every $i\in I$ there exists exactly one $k\in K$ with $(i,k)\in M$. Write $f(i)$ for that $k$. For an old histogram $n:I\to\mathbb N$, its coarse histogram is

$$
(T_f n)(k)=\sum_{i\in I:\, f(i)=k}n(i)\qquad(k\in K).
$$

## Check the relation before counting

Freeze both releases, the eligible atoms and both endpoints of every mapping pair. Reject out-of-scope endpoints. Count distinct targets per source, not rows in a mapping file. Flag zero as unmapped and more than one as ambiguous. Several sources may have the same target; a target with no sources gets a zero count. Passing these structural tests does not establish semantic equivalence or authorize a clinical coding decision.

**Derived conservation rule.** The inverse images of the targets partition the source (discard empty blocks). Summing all coarse bins therefore counts each contributing episode once. Without totality, an unmapped atom with mass one disappears; without uniqueness, assigning its whole mass to both targets doubles it. Fractional allocation is a different model and needs weights.

## Example

In an invented old release with atoms $p,q,s$ let $M=\{(p,u),(q,v),(s,u)\}$. The new histogram is $(n_p+n_s,n_q)$ in the order $u,v$. Suppose old concept $B$ contains precisely atoms $q$ and $s$. Its old subtotal is $n_q+n_s$, whereas the new $v$ reports $n_q$ alone.

## Depends on

- [Binary relation as a set of ordered pairs](../../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)

## Proof depends on

None.

## Sources

- Lehman, Leighton and Meyer, [*Mathematics for Computer Science*, Fall 2010, §7.2.1](https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/93cad640cf3ed0b23ef70688f452d4d5_MIT6_042JF10_notes.pdf): in the bipartite graph of a relation, totality gives at least one edge at each source and single-valuedness gives at most one. Together they give exactly one target per source.
- W3C, [*SKOS Reference*, Recommendation of 18 August 2009, §10, especially §10.6.8](https://www.w3.org/TR/2009/REC-skos-reference-20090818/#mapping): mapping relations are not object identity. The unique-target test above is an additional requirement of this counting model, not a SKOS axiom.
- Lehman, Leighton and Meyer, [*Mathematics for Computer Science*, Fall 2010, §11.2.3, Rule 11.2.2, “The Sum Rule”](https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/fd14182dfb1a679eda5cbd38c48c8bb5_MIT6_042JF10_chap11.pdf): counting a disjoint union. The histogram sums apply the rule to fibers of the map.
