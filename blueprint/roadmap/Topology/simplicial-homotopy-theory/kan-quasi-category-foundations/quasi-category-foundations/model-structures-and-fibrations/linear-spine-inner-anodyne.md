# The linear simplex spine is inner anodyne

For every $n\geq 0$, let the spine of $\Delta[n]$ be the subcomplex on all
vertices and the consecutive edges $0\to1\to\cdots\to n$. Its inclusion
into $\Delta[n]$ is a finite composite of pushouts of inner-horn
inclusions, hence is inner anodyne. The infinite linear spine in the
nerve of the ordered set of nonnegative integers is inner anodyne as well.

## Proof sketch

The inclusion is an identity for $n=0,1$. First fill the spine on the
vertices $0,\ldots,n-1$ by induction. Starting with $\Delta[n-1]$ and
the last edge, attach the simplex on $I\cup\{n-1,n\}$ for each nonempty
$I\subseteq\{0,\ldots,n-2\}$, in increasing order of cardinality. Use the
horn missing the face opposite $n-1$, an inner vertex. The face omitting
$n$ is already in $\Delta[n-1]$; omitting a vertex of $I$ gives an earlier
attachment or the last edge. The new missing face is $I\cup\{n\}$, so this
procedure adds every simplex not already present. Fill each successive
bounded interval at the last edge to obtain the countable version by
transfinite composition. No pushout-product lemma is required.

## Depends on

- [The simplicial standard simplex](simplicial-standard-simplex.md)
- [The simplicial horn](simplicial-horn.md)
- [Inner anodyne extensions of simplicial sets](inner-anodyne-extension.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), §2.1.2, inner-horn/inner-anodyne calculus; the explicit elementary filtration is given here.
