# Stop-dead traces for responsiveness

Let $N$ be a finite unweighted place/transition Petri net with an initial marking, a set of final markings, and transition labels in disjoint input and output alphabets $\Sigma_{\mathrm{in}}$ and $\Sigma_{\mathrm{out}}$ or equal to an invisible symbol $\tau$ outside both. The visible word of a finite firing sequence is its list of labels with all occurrences of $\tau$ removed; the sequence may be empty. A marking is a responsive stop except for inputs if no firing sequence from it has a visible word of exactly one letter belonging to $\Sigma_{\mathrm{out}}$. It is responsive-dead except for inputs if it is such a stop and no sequence from it with empty visible word reaches a final marking. The responsive stop-dead semantics is the pair $(\operatorname{rstop}(N),\operatorname{rdead}(N))$. The first set consists of visible words of firing sequences from the initial marking ending at responsive stops except for inputs; the second consists of visible words of such sequences ending at responsive-dead markings except for inputs. For an open net, use its labeled environment.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Labeled environment of an open net](open-net-environment.md)

## Proof depends on

None.

## Sources

- Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance for open systems with unbounded message queues", Information Processing Letters 114(12), 663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 4, Definition 16, p. 6, and the open-net trace convention after Definition 5, p. 2.
