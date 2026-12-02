# Composition preserves well-behaved and total lenses

Running two lenses in sequence gives a lens, and the round-trip laws and totality of the parts carry over to the composite.

For lenses $l$ and $k$, the composite $l;k$ is

$$(l;k){\nearrow}\, c = k{\nearrow}(l{\nearrow} c), \qquad (l;k){\searrow}(a, c) = l{\searrow}\bigl(k{\searrow}(a,\, l{\nearrow} c),\, c\bigr):$$

the view is extracted in two stages, and an edited view is first put by $k$ into the intermediate view $l{\nearrow} c$ and the result then put by $l$ into $c$.

The source states this with a placeholder $\Omega$ ("missing") for absent concrete views. For $S \subseteq V$ let $S_\Omega = S \cup \{\Omega\}$, and write $C \overset{\Omega}{\rightleftharpoons} A$ for the well-behaved lenses from $C_\Omega$ to $A_\Omega$ satisfying: $l{\nearrow}\Omega = \Omega$; $l{\searrow}(\Omega, c) = \Omega$ for every $c$; $l{\nearrow} c \ne \Omega$ for $c \ne \Omega$; and $l{\searrow}(a, c) \ne \Omega$ for $a \ne \Omega$ and every $c$, including $\Omega$. Write $C \overset{\Omega}{\Leftrightarrow} A$ for the total ones.

**Theorem.** For all $A, B, C \subseteq V$:

- if $l \in C \overset{\Omega}{\rightleftharpoons} B$ and $k \in B \overset{\Omega}{\rightleftharpoons} A$, then $l;k \in C \overset{\Omega}{\rightleftharpoons} A$;
- if $l \in C \overset{\Omega}{\Leftrightarrow} B$ and $k \in B \overset{\Omega}{\Leftrightarrow} A$, then $l;k \in C \overset{\Omega}{\Leftrightarrow} A$.

Since every lens in $C \overset{\Omega}{\rightleftharpoons} A$ is also in $C \rightleftharpoons A$, and every lens in $C \overset{\Omega}{\Leftrightarrow} A$ is in $C \Leftrightarrow A$, the composite is well behaved (respectively total) in the ordinary sense. Well-behavedness of the composite needs only well-behavedness of the parts; totality needs totality of both.

The classes of well-behaved and very well-behaved lenses, as laws on total functions, are closed under composition. Not every useful lens is very well behaved: combinators such as mapping over the children of a tree, flattening and merging satisfy GetPut and PutGet but violate PutPut.

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Proof depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Expansion

- GetPut for l;k: k's GetPut at l-get(c), then l's GetPut at c (with the partial order on definedness).
- PutGet for l;k: l's PutGet then k's PutGet.
- Totality: definedness of k's putback on (a, l-get(c)) and of l's putback on the result, using the Get and Put inclusions.
- Omega conventions (1)-(4) preserved by composition; Lemma 3.20 transfer to the ordinary classes.

## Sources

- [J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007](https://doi.org/10.1145/1232420.1232424): Section 3, "Dealing with creation" (the placeholder $\Omega$, conventions (1)–(4), the classes $C \overset{\Omega}{\rightleftharpoons} A$ and $C \overset{\Omega}{\Leftrightarrow} A$) and Lemma 3.20; Section 4, the composition combinator with Lemma 4.3 (well-behavedness) and Lemma 4.4 (totality); and the remark after the PutPut law in Section 3 that map, flatten, merge and conditionals fail PutPut (see its Sections 5 and 9)
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223](https://doi.org/10.1007/978-3-319-19797-5_10): Section 1: the classes of well-behaved and very well-behaved lenses are closed under lens composition
