# Deducibility from hypotheses in K with extra axioms

Let $\Lambda$ and $\Gamma$ be sets of modal formulas. The formulas deducible in the normal modal
logic [$\mathbf{K} \oplus \Lambda$](derivable.md), K with the extra axioms $\Lambda$, from the
hypotheses $\Gamma$ form the least set of modal formulas that contains every member of $\Gamma$
and every theorem of $\mathbf{K} \oplus \Lambda$ and is closed under modus ponens: whenever it
contains $\varphi \to \psi$ and $\varphi$, it contains $\psi$.

Necessitation applies to theorems only, not to hypotheses.

## Sources

- [`Cslib.Modal.Deduces`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L93-L96)
