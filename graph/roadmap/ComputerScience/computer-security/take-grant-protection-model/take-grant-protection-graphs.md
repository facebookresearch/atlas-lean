# Take–grant protection graphs

A *protection graph* is a finite directed graph whose vertices are *subjects* (active entities) or *objects* (passive entities), with at most one edge from a vertex
$a$ to a vertex $b$, labelled by a nonempty subset $\lambda(a, b)$ of a finite set of rights $R \supseteq \{r, w, t, g\}$ (read, write, take, grant). An empty label means
that there is no edge.

## Remarks

The source's claims beyond the statement above. For the separate graph rewriting rules and the resulting reachability relation, see Bishop, Section 2.

## Sources

- M. Bishop, "Conspiracy and information flow in the take-grant protection model", *Journal of Computer Security* 4(4):331–359, 1996, author copy at <http://nob.cs.ucdavis.edu/bishop/papers/1996-jcs/tgconsp.pdf>: Section 2, the protection graph and the de jure rules take, grant, create and remove.
