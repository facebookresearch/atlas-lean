# Stop-dead traces for deadlock freedom

Let $N$ be a finite unweighted place/transition Petri net with an initial marking and a set of final markings. Each transition carries a label in one of two disjoint alphabets $\Sigma_{\mathrm{in}}$ and $\Sigma_{\mathrm{out}}$, or the invisible label $\tau$ outside both. A marking is a stop except for inputs if every enabled transition has a label in $\Sigma_{\mathrm{in}}$; it is dead except for inputs if it is such a stop and is not final. The visible word of a finite firing sequence, possibly empty, is its sequence of labels with all occurrences of $\tau$ removed. The stop-dead semantics is the pair $(\operatorname{stop}(N),\operatorname{dead}(N))$: the first set contains the visible words of firing sequences from the initial marking ending at a stop except for inputs, and the second contains those of sequences from the initial marking ending at a marking dead except for inputs. For an open net these sets are computed in its labeled environment.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Labeled environment of an open net](open-net-environment.md)

## Proof depends on

None.

## Sources

- Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance for open systems with unbounded message queues", Information Processing Letters 114(12), 663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 3, Definition 9, p. 3, and the open-net trace convention after Definition 5, p. 2.
