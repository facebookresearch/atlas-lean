# Slices of a De Morgan topos are De Morgan

Let $\mathcal S$ be a De Morgan elementary topos. For every object $B\in\mathcal S$,
the slice topos $\mathcal S/B$ is De Morgan.

For an object $x:X\to B$ of the slice, subobjects of $x$ are precisely subobjects of
$X$ in $\mathcal S$, with their maps to $B$ obtained by composition with $x$. This
identification preserves the Heyting-algebra operations, so the all-stages law
$\neg P\vee\neg\neg P=\top$ transfers to the slice. No choice, NNO or cohesion
hypothesis is required.

## Depends on

- [De Morgan topos](de-morgan-topos.md)
- [Elementary topos](../../../elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, TAC 30 (2015), 909–932,
  the paragraph before Corollary 8.7 states closure of De Morgan toposes under slicing;
  its proof applies this to every $\mathcal S/B$.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
