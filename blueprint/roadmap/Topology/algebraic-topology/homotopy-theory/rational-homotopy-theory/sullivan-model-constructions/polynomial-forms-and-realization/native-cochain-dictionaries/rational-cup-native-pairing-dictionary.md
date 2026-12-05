# The native rational graded pairing is the front-back cochain product

Feed the actual chain map ΔK and coefficient multiplication Q⊗Q→Q into the existing rational-linear Yoneda graded pairing. Under the rational Hom/function dictionary, its (p,q)-component is exactly f(front_p σ)g(back_q σ). Its Leibniz, associativity and unit equations therefore give the ordinary front-back cochain algebra on all simplex functions.

## Proof sketch

Make the common-U lifted-rational choice in the coefficient/function dictionary; the native object and scalar below are Q_U, then transported to Q. The pairing selects the (p,q)-summand of ΔK, then applies the two cochains and rational multiplication. The chain-diagonal component computes its value on every simplex basis. The generic native pairing supplies the Koszul Leibniz equation only after this actual chain map is supplied. The chain-comonoid equations give associativity and the zero-degree counit gives the constant unit. The function comparison preserves each degree and Q-scalar structure.

## Depends on

- [The actual rational chain diagonal feeding Alexander–Whitney](rational-chain-diagonal-from-native-aw.md)
- [The specified rational chain diagonal is coassociative and counital](rational-chain-diagonal-comonoid.md)
- [Rational linear Hom cochains are all simplex functions](rational-linear-hom-function-dictionary.md)
- [A common-universe rational cochain dictionary](lifted-rational-function-cochain-dictionary.md)

## Proof depends on

- [Linear Yoneda Cochain Graded Pairing](../../../../../../../Algebra/not-yet-classified/linear-yoneda-cochain-pairing/linear-yoneda-cochain-graded-pairing.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983) — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1 and Theorem14.6 pp178–182; the actual coefficient/cochain objects of Theorem14.18 pp185–186.
