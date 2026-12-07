# Proofs of the cut-free inference system

For any atom type and one-sided sequent $\Gamma$, a finite multiset of classical linear-logic propositions, a cut-free proof of $\Gamma$ is a proof of $\Gamma$ in the full calculus together with evidence that its derivation contains no application of the cut rule. This defines a subtype of proofs, not the assertion that every provable sequent has a cut-free proof.

## Sources

- [Cut-freeness predicate](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/LinearLogic/CLL/CutFree.lean#L32-L41) and [cut-free proof subtype](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/LinearLogic/CLL/CutFree.lean#L164-L172); pinned CSLib [sequents and the cut rule](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/LinearLogic/CLL/Basic.lean#L172-L195).
