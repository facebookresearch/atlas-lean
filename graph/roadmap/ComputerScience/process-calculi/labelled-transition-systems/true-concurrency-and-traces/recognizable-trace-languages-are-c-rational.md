# Ochmański: recognizable trace languages are the star-connected rational ones

Kleene's theorem survives commutation if iteration is restricted: the recognizable trace languages are exactly those built from finite sets by union, concatenation and star applied only to connected languages.

**Theorem (Ochmański, 1985).** Let $(\Sigma, I)$ be an independence alphabet and let $M(\Sigma, I)$ be the induced trace monoid. Call a trace language c-rational (star connected) when it can be built from finite languages by union, concatenation and the iteration operation applied only to languages all of whose elements have connected dependence graph. Then a subset of the trace monoid is recognizable, that is, recognized by a finite monoid homomorphism (equivalently, it is the image of a regular trace-closed word language), if and only if it is c-rational. Without the connectedness restriction rationality is strictly weaker than recognizability, since the iteration of a disconnected language need not be recognizable.

## Expansion

A formalization needs trace monoids, recognizability by finite monoids, rational and c-rational expressions, and the dependence graph of a trace with the notion of connectedness. One direction shows that c-rational languages are recognizable, by closure properties of recognizable sets together with a lemma that the iteration of a connected recognizable language is recognizable.

The converse constructs a c-rational expression from a finite monoid recognizing the language, by decomposing accepted traces into connected blocks and proving that the decomposition is regular.

Key unstated prerequisites needed before this node is ready for formalization:

- Trace monoids, recognizability by finite monoid homomorphisms, and closure properties.
- Dependence graphs of traces and the notion of a connected trace language.
- The decomposition of recognizable trace languages into connected blocks used to build c-rational expressions.

## Depends on

- [Existential abstraction of a labelled transition system](../../existential-abstraction-of-labelled-transition-s/exists-abs.md)

## Proof depends on

- [Existential abstraction of a labelled transition system](../../existential-abstraction-of-labelled-transition-s/exists-abs.md)
- [Strong bisimilarity implies weak bisimilarity](../../bisimulation/to-hom-weak-bisimilarity.md)

## Sources

- E. Ochmański, "Recognizable trace languages", in V. Diekert and G. Rozenberg (eds.), *The Book of Traces*, World Scientific, 1995, 167–204, [https://doi.org/10.1142/9789814261456_0006](https://doi.org/10.1142/9789814261456_0006) (Section on Kleene's theorem for traces — recognizable equals c-rational).
