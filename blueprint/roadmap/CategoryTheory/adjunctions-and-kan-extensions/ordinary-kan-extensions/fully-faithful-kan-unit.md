# The pointwise Kan unit along a fully faithful functor

Let $L:\mathcal C\to\mathcal D$ be fully faithful and let $F:\mathcal C\to\mathcal H$ be an ordinary functor. Assume its pointwise left Kan extension exists. Its unit $F\Rightarrow(\operatorname{Lan}_L F)\circ L$ is a natural isomorphism.

## Proof sketch

For $c\in\mathcal C$, the comma category $L/Lc$ has terminal object $(c,1_{Lc})$. A morphism from $(d,a:Ld\to Lc)$ to this object is the unique $f:d\to c$ with $L(f)=a$, using fullness and faithfulness. The colimit of its diagram is therefore $F(c)$, and the unit component is its terminal-object colimit leg. Compatibility with maps in $\mathcal C$ follows from the pointwise unit's naturality.

## Depends on

- [Pointwise left Kan construction](pointwise-left-kan-construction.md)

## Proof depends on

- [The comma-colimit universal property](pointwise-left-kan-universal-property.md)

## Sources

- C. Rezk, *The congruence criterion for power operations in Morava E-theory*, Homology, Homotopy and Applications 11(2) (2009), 327–379 — [published edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §4.1, p. 342, fully faithful comparison. The terminal-object proof is the displayed derivation of that settled statement.
