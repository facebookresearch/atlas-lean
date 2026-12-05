# Transporting a summary between reconciled releases

If two representations pair up the same measurement occasions, preserve their decoded data and make the same inclusion decisions, reindexing cannot change the named counts or spot sum. Preserving the trace requires a separate correspondence of source pointers.

Let $C,C'$ be [canonical maps](occasion-agreement-and-lineage.md) with finite occasion domains $I,I'$. Write their entries as $(u_i,v_i,F_i)$ and $(u'_j,v'_j,F'_j)$. Fix inclusion predicates $P,P'$ on these domains (for example at one specified time and purpose), and set $E=\{i\in I:P(i)\}$, $E'=\{j\in I':P'(j)\}$. For a set $E$ of occasions define its summary as the ordered tuple

$$
 (|E|,\ |\{i\in E:v_i\text{ is known}\}|,\ \sum_{i\in E} z(v_i),\ |\{u_i:i\in E\}|),
$$

where $z(\mathsf{missing})=0$ and $z(\mathsf{known}(n))=n$. Missing is not a known zero: only the latter contributes to the second count.

Suppose $f:I\to I'$ is bijective and $g$ is injective on the represented units of $C$, with $u'_{f(i)}=g(u_i)$ for every $i$. Suppose also that $v'_{f(i)}=v_i$ and $P'(f(i))\iff P(i)$ for every $i\in I$. Then the two summary tuples are equal. If in addition $h$ bijects the source pointers represented in the two maps and $h(F_i)=F'_{f(i)}$ for every $i$ (direct image), the map $(i,s)\mapsto(f(i),h(s))$ bijects the two eligible trace relations $\{(i,s):i\in E,\ s\in F_i\}$ and its primed counterpart.

## Proof idea

Restrict $f$ first to eligible occasions and then to eligible occasions with known values. Reindex the sum on the first restriction. The image of the eligible unit set under $g$ is the entire eligible unit set on the right, and injectivity gives equality of cardinalities. For the trace, apply the two bijections to the pair and use the fiber-image equation in both directions. Nothing about permission at a different time or purpose follows without new predicate agreement.

## Tests of the hypotheses

If two eligible occasions on different tiles are reassigned to one tile, their counts and sum may survive while the unit count falls from two to one. Conversely, deleting a source pointer for an overlapping occasion can preserve all four numbers while breaking trace equality. The same four numbers do not certify any of the correspondences in the hypotheses.

## Depends on

- [Agreement and source pointers at an occasion key](occasion-agreement-and-lineage.md)

## Proof depends on

- [Agreement and source pointers at an occasion key](occasion-agreement-and-lineage.md)

## Sources

- [Hammack, *Book of Proof*, third edition, §§12.2, 12.5 and 14.1](https://richardhammack.github.io/BookOfProof/Main.pdf): restrictions of one-to-one correspondences and equality of cardinality by bijection. The argument uses these facts on the finite selected sets, not a converse from counts to identity.
- [Green, Karvounarakis and Tannen, *Provenance Semirings* (2007), §3, Definition 3.2](https://web.cs.ucdavis.edu/~green/papers/pods07.pdf): selection retains the chosen coefficients and projection sums over a finite fiber. For natural-number annotations, a bijective reindexing with unchanged coefficients preserves the sum.
