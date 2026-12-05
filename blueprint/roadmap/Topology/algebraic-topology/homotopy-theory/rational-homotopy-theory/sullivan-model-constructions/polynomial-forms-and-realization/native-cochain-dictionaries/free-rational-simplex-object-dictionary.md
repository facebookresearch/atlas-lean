# The native free rational simplex object

For arbitrary K, let FK be the simplicial rational-module object obtained by whiskering K with the coefficient copower functor at Q. Its degree-n module is the direct sum of copies of Q indexed by K_n. A simplex operator sends the basis vector eσ to e_{α*σ}. The native rational simplicial chain complex is AFMC(FK).

## Proof sketch

In degree $n$, the coproduct of copies of $\mathbb Q$ on the simplices has basis $e_\sigma$. A simplex operator acts by $e_\sigma\mapsto e_{\alpha^*\sigma}$, so the simplicial identities can be checked on the basis. The alternating-face complex has the usual simplicial-chain groups and differential on those generators.

## Depends on

- [The simplicial-chain bifunctor with arbitrary coefficients](../../../../../../simplicial-homotopy-theory/simplicial-chain-models/simplicial-chain-complex-functor.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983) — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1 and Theorem14.6 pp178–182; the actual coefficient/cochain objects of Theorem14.18 pp185–186.
