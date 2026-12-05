# The actual rational chain diagonal feeding Alexander–Whitney

Define ΔK:C_*(K;Q)→C_*(K;Q)⊗C_*(K;Q) as AFMC(dK) followed by AW(FK,FK). For n=p+q, its (p,q)-component sends eσ to e_{front_p σ}⊗e_{back_q σ}. Its source is AFMC(FK), while the source of the AW factor alone is AFMC(FK⊗FK).

## Proof sketch

Make the common-U lifted-rational choice in the coefficient/function dictionary; the native object and scalar below are Q_U, then transported to Q. The first arrow is the alternating-face functor applied to the specified simplicial diagonal. Compose it with the exact native AW chain map, whose degree-n formula is the finite antidiagonal sum of front/back faces. The free-simplex generator formula of dK gives the displayed component. Rational modules satisfy the native preadditive, monoidal-preadditive and finite-coproduct hypotheses; the natural-index tensor total in each degree is finite.

## Depends on

- [The simplicial diagonal of the free rational simplex object](free-simplex-diagonal.md)
- [A common-universe rational cochain dictionary](lifted-rational-function-cochain-dictionary.md)

## Proof depends on

- [The Alexander–Whitney map](../../../../../../../CategoryTheory/not-yet-classified/alexander-whitney/alexander-whitney.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983) — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1 and Theorem14.6 pp178–182; the actual coefficient/cochain objects of Theorem14.18 pp185–186.
