# When an additive query descends to the histogram quotient

Let $f:I\to K$ map finite old atoms to coarse bins, and let $T_f$ be its histogram map. Put $D=\mathbb N^I$ and $n\sim n'$ exactly when $T_f n=T_f n'$. Write $\pi:D\to D/{\sim}$ for the quotient map. For integer weights $w:I\to\mathbb Z$, let $Q_w(n)=\sum_{i\in I}w(i)n(i)$. The following are equivalent:

- There is a function $g:D/{\sim}\to\mathbb Z$ with $Q_w=g\circ\pi$.
- There is exactly one such function $g$.
- For every $n,n'\in D$, if $T_f n=T_f n'$ then $Q_w(n)=Q_w(n')$.

## Proof idea

A function on classes must agree on equivalent representatives. Conversely, set $g([n])=Q_w(n)$. The last condition makes this independent of the representative. Every class has a representative, which forces the value of any such $g$ on that class. This is the well-definedness criterion in Tanaka’s Proposition 18.1.1 with the equivalence relation and query above.

## Expansion

**Derived: replace classes with attainable reports.** Send $[n]$ to $T_f n$. This is well defined and injective by the definition of $\sim$, and its image is exactly $T_f(D)$. Transporting $g$ across this bijection gives the unique recovering function on the attainable coarse histograms. This identification is an additional step, not a different definition of the quotient map.

**Derived: test individual atoms.** On all old histograms $\mathbb N^I$, recovery is possible if and only if $w(i)=w(j)$ whenever $f(i)=f(j)$. For necessity, put one episode at $i$ or at $j$: the unit histograms have equal coarse reports but would give different answers if the weights differed.

**Derived: an additive extension.** Conversely, give each target $k$ with a nonempty fiber its common weight $v(k)$, and give unused targets weight zero. For any $m\in\mathbb N^K$ set $h(m)=\sum_{k\in K}v(k)m(k)$. This map into $\mathbb Z$ is additive. Regrouping the finite sum over old atoms by their targets gives $h(T_f n)=Q_w(n)$. This proves sufficiency and extends the recovering function to all coarse histograms. Only its values on the image are forced; an unused target's weight is not determined by old reports.

## Work it out

Merge the first and third coordinates of $(a,b,x)$ and keep the second. Weights $(1,0,1)$ survive; $(0,1,1)$ do not. Remove the hypothesis that **all** old histograms are admissible: on the restricted population $x=0$, the latter query is just $b$, even though the first and third weights differ. The unit histogram in the third coordinate, essential to the necessity proof, is no longer admissible.

## Depends on

- [A crosswalk on atomic categories](atomic-crosswalk.md)
- [Quotient set: the set of equivalence classes](../../../../../SetTheory/sets-functions-relations/quotient-set.md)

## Proof depends on

- [A crosswalk on atomic categories](atomic-crosswalk.md)
- [Quotient set: the set of equivalence classes](../../../../../SetTheory/sets-functions-relations/quotient-set.md)

## Sources

- Tanaka, [Reading 18, “Well-definedness,” Proposition 18.1.1 (a), (b) and (d)](https://www.hiroleetanaka.com/pdfs/2025-01-spring-3330-reading-18.pdf): existence and uniqueness of a function on the quotient, and constancy on equivalence classes. This is the source of the statement above.
- Lehman, Leighton and Meyer, [*Mathematics for Computer Science*, Fall 2010, §11.2.3, Rule 11.2.2, “The Sum Rule”](https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/fd14182dfb1a679eda5cbd38c48c8bb5_MIT6_042JF10_chap11.pdf): counting over disjoint fibers, used to regroup the sum in the derived extension.
