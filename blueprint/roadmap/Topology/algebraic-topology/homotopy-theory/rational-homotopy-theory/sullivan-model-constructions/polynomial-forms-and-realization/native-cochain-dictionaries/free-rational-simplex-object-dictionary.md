# The native free rational simplex object

For arbitrary K, let FK be the simplicial rational-module object obtained by whiskering K with the coefficient copower functor at Q. Its degree-n module is the direct sum of copies of Q indexed by K_n. A simplex operator sends the basis vector eσ to e_{α*σ}. The native rational simplicial chain complex is AFMC(FK).

## Proof sketch

Make the common-U lifted-rational choice in the coefficient/function dictionary; the native object and scalar below are Q_U, then transported to Q. Unfold the exact coefficient copower and simplicial whiskering in SSet.chainComplexFunctor. Its coproduct universal property supplies the basis maps. The native simplicial chain definition is obtained by applying the alternating-face complex functor to this same object. Keep the ambient module universe large enough for K; no restriction to a finite or universe-zero simplex set is introduced.

## Depends on

- [The simplicial-chain bifunctor with arbitrary coefficients](../../../../../../simplicial-homotopy-theory/simplicial-chain-models/simplicial-chain-complex-functor.md)
- [A common-universe rational cochain dictionary](lifted-rational-function-cochain-dictionary.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983) — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1 and Theorem14.6 pp178–182; the actual coefficient/cochain objects of Theorem14.18 pp185–186.
