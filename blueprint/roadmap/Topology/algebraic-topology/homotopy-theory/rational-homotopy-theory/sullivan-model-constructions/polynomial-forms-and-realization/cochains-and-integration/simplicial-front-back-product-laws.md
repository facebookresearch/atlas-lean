# Associativity and the Leibniz rule for the front-back product

The front-back product is associative and unital and satisfies δ(f∪g)=δf∪g+(−1)^p f∪δg for f∈C^p(K;Q). Hence C^*(K;Q) is an associative rational cochain algebra.

## Proof sketch

The chain-diagonal pairing is the front–back product. Both bracketings of a triple product restrict to the same consecutive faces with overlap at the two cut vertices. The constant zero-degree cochain of value $1$ is the unit. On a $(p+q+1)$-simplex, the deletions through $p$ in the coboundary of $f\smile g$ come from $\delta f\smile g$, and the remaining deletions come from $(-1)^p f\smile\delta g$. The extra last-front and first-back deletions are the same term with opposite signs.

## Depends on

- [Rational simplicial cochains with the front-back product](simplicial-rational-cochain-algebra.md)

## Proof depends on

- [The native rational graded pairing is the front-back cochain product](../native-cochain-dictionaries/rational-cup-native-pairing-dictionary.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983), 1–261 — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1, p178; explicit front/back-face calculation.
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.2, pp. 206–207, especially Lemma 3.6, for the front–back formula and the Leibniz cancellation.
