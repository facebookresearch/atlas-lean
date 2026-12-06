# Existence lemma

Let $\Lambda$ be a set of modal formulas,
[$\mathrm{K} \oplus \Lambda$](../normal-modal-logics/derivable.md) the Hilbert system of K extended
by the extra axioms $\Lambda$, $M$ a canonical world, that is, a set of modal formulas maximal among
the sets consistent relative to $\mathrm{K} \oplus \Lambda$, and $\varphi$ a modal formula. If
$\Box\varphi \notin M$, then there is a canonical world $N$ with $\varphi \notin N$ that is
accessible from $M$ in the canonical relation: every $\psi$ with $\Box\psi \in M$ lies in $N$.

## Sources

- [`Cslib.Modal.CanonicalWorld.exists_rel_not_mem`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Canonical.lean#L213-L228)
