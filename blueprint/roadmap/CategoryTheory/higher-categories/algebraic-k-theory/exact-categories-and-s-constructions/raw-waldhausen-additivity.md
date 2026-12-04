# Waldhausen additivity before Morita normalization

For a Waldhausen category $\mathcal C$ with the gluing axiom, the source and quotient
functors from its category of cofiber sequences induce an equivalence $K(E(\mathcal
C))\simeq K(\mathcal C)\oplus K(\mathcal C)$ of connective spectra. Consequently a
natural cofiber sequence of exact functors $F\to G\to H$ induces $K(G)\simeq K(F)+K(H)$
as maps of spectra. This uses the original Waldhausen categories, without replacing them
by their idempotent completions.

## Proof sketch

Apply the extension-category additivity theorem to each iterated S-construction. The
source/quotient equivalences commute with the delooping maps; functor additivity follows
by applying the cofiber-sequence functor.

## Depends on

- [The Waldhausen K-theory spectrum](waldhausen-k-theory-spectrum.md)

## Sources

- C. A. Weibel, The K-book: An introduction to algebraic K-theory, Graduate Studies in Mathematics 145, AMS, 2013 — [checked edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), V Theorems 1.1–1.2 and Corollary 1.3.1.

## Expansion

1. Construct the full Waldhausen structures on $\mathcal C$ and its category $E(\mathcal C)$ of cofiber sequences, including gluing and the exact source/quotient functors.
2. Prove additivity at the S-construction space level with the full gluing hypotheses and compatible simplicial structure.
3. Prove compatibility with iterated S-constructions and their structure maps to obtain the spectrum equivalence.
4. Construct the cofiber-sequence functor for a natural cofiber sequence of exact functors and deduce the stated equality in the mapping space of spectra.

The full ordinary Waldhausen and S-construction models remain prerequisites of these statements.
