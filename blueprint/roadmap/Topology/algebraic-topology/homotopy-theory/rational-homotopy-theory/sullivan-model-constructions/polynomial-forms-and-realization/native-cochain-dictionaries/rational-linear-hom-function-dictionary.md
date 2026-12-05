# Rational linear Hom cochains are all simplex functions

Apply the existing rational-linear Hom cochain functor to C_*(K;Q) with coefficient Q. Its degree-p module identifies naturally and Q-linearly with Map(K_p,Q) by evaluation on eσ. Under this isomorphism the differential is δf(σ)=Σi(−1)^i f(δiσ), and chain-map precomposition is ordinary simplicial pullback.

## Proof sketch

Make the common-U lifted-rational choice in the coefficient/function dictionary; the native object and scalar below are Q_U, then transported to Q. A rational-linear map from the coproduct of copies of Q is specified by its value on the basis vector 1 in every summand; an arbitrary function gives its inverse by finite linear extension. The native Hom differential is precomposition with the native chain differential. Evaluating that composite on a generator gives the alternating-face formula. This compares the Module(Q)-valued linear Hom object, not an unrelated Ab-valued complex or normalized model.

## Depends on

- [The native free rational simplex object](free-rational-simplex-object-dictionary.md)
- [A common-universe rational cochain dictionary](lifted-rational-function-cochain-dictionary.md)

## Proof depends on

- [Linear Hom Cochain Complex Functor](../../../../../../../Algebra/not-yet-classified/linear-hom-cochain-complex/linear-hom-cochain-complex-functor.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983) — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1 and Theorem14.6 pp178–182; the actual coefficient/cochain objects of Theorem14.18 pp185–186.
