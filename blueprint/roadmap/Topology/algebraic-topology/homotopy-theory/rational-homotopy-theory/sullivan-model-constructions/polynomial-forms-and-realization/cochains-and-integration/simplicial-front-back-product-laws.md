# Associativity and the Leibniz rule for the front-back product

The front-back product is associative and unital and satisfies δ(f∪g)=δf∪g+(−1)^p f∪δg for f∈C^p(K;Q). Hence C^*(K;Q) is an associative rational cochain algebra.

## Proof sketch

Use the complete rational cup/native-pairing dictionary: the specified simplicial free-basis diagonal is first sent through AFMC and then the native AW map. The resulting actual chain diagonal, with coefficient multiplication Q⊗Q→Q, feeds the existing Module(Q)-valued graded pairing. Its function dictionary gives the ordinary front/back product. The actual diagonal/comonoid equations provide associativity and the unit, and the generic graded-pairing equation provides the signed Leibniz rule. No native AW map with the wrong source object or generic Ab-valued Hom substitution is used.

## Depends on

- [Rational simplicial cochains with the front-back product](simplicial-rational-cochain-algebra.md)

## Proof depends on

- [The native rational graded pairing is the front-back cochain product](../native-cochain-dictionaries/rational-cup-native-pairing-dictionary.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983), 1–261 — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1, p178; explicit front/back-face calculation.
