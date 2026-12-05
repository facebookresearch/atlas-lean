# The simplicial diagonal of the free rational simplex object

There is a specified rational-linear simplicial map dK:FK→FK⊗FK with dK(eσ)=eσ⊗eσ, and a simplicial counit cK:FK→constant(Q) with cK(eσ)=1. The diagonal is defined linearly on the simplex basis, not by x↦x⊗x on an arbitrary vector.

## Proof sketch

Make the common-U lifted-rational choice in the coefficient/function dictionary; the native object and scalar below are Q_U, then transported to Q. In each degree define the two maps by the coproduct universal property and Q-linearity. For every simplex operator, both composites on eσ give e_{α*σ}⊗e_{α*σ}, respectively 1, so the component maps are simplicial. The coefficient is the tensor unit Q in rational modules; an arbitrary coefficient object has no such diagonal without additional comonoid data.

## Depends on

- [The native free rational simplex object](free-rational-simplex-object-dictionary.md)
- [A common-universe rational cochain dictionary](lifted-rational-function-cochain-dictionary.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983) — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1 and Theorem14.6 pp178–182; the actual coefficient/cochain objects of Theorem14.18 pp185–186.
