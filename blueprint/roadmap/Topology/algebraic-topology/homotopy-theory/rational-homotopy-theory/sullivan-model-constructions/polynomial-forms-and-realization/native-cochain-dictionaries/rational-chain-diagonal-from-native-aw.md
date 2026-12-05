# The actual rational chain diagonal feeding Alexander–Whitney

Define ΔK:C_*(K;Q)→C_*(K;Q)⊗C_*(K;Q) as AFMC(dK) followed by AW(FK,FK). For n=p+q, its (p,q)-component sends eσ to e_{front_p σ}⊗e_{back_q σ}. Its source is AFMC(FK), while the source of the AW factor alone is AFMC(FK⊗FK).

## Proof sketch

The alternating-face complex of the simplicial diagonal sends a simplex generator to its diagonal tensor. The Alexander–Whitney map then contributes a front–back term for each $p+q=n$, giving the displayed component. The sum in each total degree is finite.

## Depends on

- [The simplicial diagonal of the free rational simplex object](free-simplex-diagonal.md)

## Proof depends on

- [The Alexander–Whitney map](../../../../../../../CategoryTheory/not-yet-classified/alexander-whitney/alexander-whitney.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983) — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1 and Theorem14.6 pp178–182; the actual coefficient/cochain objects of Theorem14.18 pp185–186.
