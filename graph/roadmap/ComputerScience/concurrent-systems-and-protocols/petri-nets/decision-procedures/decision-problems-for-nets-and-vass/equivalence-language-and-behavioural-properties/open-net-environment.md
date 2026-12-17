# Labeled environment of an open net

Let $N$ be a finite unweighted place/transition Petri net with an initial marking and a set of final markings. Let $P$, $I$, and $O$ partition its places. Assume that places in $I$ have no incoming arcs, places in $O$ have no outgoing arcs, and all places in $I\cup O$ have zero tokens in the initial marking and every final marking. Assume also that $I$ and $O$ are either both empty or both nonempty. To form the labeled environment $\operatorname{env}(N)$, rename each interface place $p\in I\cup O$ to a distinct fresh buffer place $b_p$, carrying the arcs and markings over by this renaming. Label every original transition by the invisible symbol $\tau$, chosen outside $I\cup O$. For each $p\in I\cup O$, add a distinct fresh transition $a_p$ with label $p$ and a single incident arc: $a_p\to b_p$ if $p\in I$, and $b_p\to a_p$ if $p\in O$. The input alphabet is $I$ and the output alphabet is $O$.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)

## Proof depends on

None.

## Sources

- Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance for open systems with unbounded message queues", Information Processing Letters 114(12), 663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 2, Definition 5, p. 2 (input hypotheses from Definition 3).
