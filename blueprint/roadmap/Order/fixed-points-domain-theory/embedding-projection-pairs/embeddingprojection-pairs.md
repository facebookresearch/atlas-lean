# Embedding–projection pairs

For $\omega$-complete partial orders $D$ and $E$, an *embedding–projection pair* from $D$ to $E$ is a pair of $\omega$-Scott-continuous maps, monotone maps preserving suprema of $\omega$-chains, $e : D \to E$ and $p : E \to D$ with $p(e(x)) = x$ for every $x \in D$ and $e(p(y)) \sqsubseteq y$ for every $y \in E$.

## Remarks

Abramsky and Jung take pointed $\omega$-complete partial orders and continuous maps, with $p \circ e = \mathrm{id}_D$ and $e \circ p \sqsubseteq \mathrm{id}_E$; no least element is needed for the definition. Embedding–projection pairs [compose](trans.md), and an embedding–projection pair $(e, p)$ from $D$ to $E$ lifts to one from $[D \to D]$ to $[E \to E]$, given by $f \mapsto e \circ f \circ p$ and $g \mapsto p \circ g \circ e$.

## Sources

- S. Abramsky and A. Jung, "Domain theory", in *Handbook of Logic in Computer Science*, vol. 3, Oxford University Press, 1994
