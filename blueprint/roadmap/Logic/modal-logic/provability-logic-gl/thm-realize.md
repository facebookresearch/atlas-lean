# Realizations of theorems of K with extra axioms are theorems

In a Hilbert–Bernays–Löb provability structure, if $T \vdash f^*(\psi)$ for every extra axiom $\psi$
of [$\mathrm{K} \oplus \Lambda$](../normal-modal-logics/derivable.md), K with the extra axioms
$\Lambda$, then $T \vdash f^*(\varphi)$ for every theorem $\varphi$ of $\mathrm{K} \oplus \Lambda$.

Proof: induction on the derivation. The propositional axioms and modus ponens are those of $T$, the
distribution axiom is realized by D2 and necessitation by D1.

## Background

- [Arithmetical realization of a modal formula](realize.md)
- [Theorems of K with extra axioms](../normal-modal-logics/derivable.md)

## Sources

- [`Cslib.Modal.HilbertBernaysLobStructure.thm_realize`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/ProvabilityLogic/ArithmeticalSoundness.lean#L107-L117)
