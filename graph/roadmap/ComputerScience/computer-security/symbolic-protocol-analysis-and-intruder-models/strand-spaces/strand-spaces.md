# Strand spaces

Let $A$ be a set of terms, the algebra freely generated from a set $\mathsf T$ of texts and a set $\mathsf K$ of keys by encryption $\{h\}_K$ and concatenation $g\,h$. A *signed term* is $+t$ (transmission) or $-t$ (reception) for $t \in A$. A *strand space* over $A$ is a set
$\Sigma$ with a trace mapping $\mathrm{tr} : \Sigma \to (\pm A)^*$ to finite sequences of signed terms; the trace mapping need not be injective, so that distinct strands may have the same trace.

## Remarks

The source's claims beyond the statement above. A subterm can occur inside a concatenation or in the payload of an encryption; the key used for encryption does not by itself count as a subterm (§2.4, Definition 2.11). A node singles out a signed event by its strand and position. Edges record successive events on a strand or a transmission and reception of the same message (§2.1, Definition 2.3, items 1–4). A term originates at a send event if it occurs there and at no earlier event on that strand. Unique origination means there is just one such node (items 5–8).

## Sources

- F. J. Thayer Fábrega, J. C. Herzog and J. D. Guttman, "Strand spaces: proving security protocols correct", *Journal of Computer Security* 7:191–230, 1999, copy at <http://web.cs.wpi.edu/~guttman/pubs/jcs_strand_spaces.pdf>: Section 2.1 (Definitions 2.1–2.3) and Section 2.4 (Axioms 1–2 on free encryption and Definition 2.11, the subterm relation).
