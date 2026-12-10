# Negation introduction

Let $\Lambda$ and $\Gamma$ be sets of modal formulas and $\varphi$ a formula. If $\bot$ is a local
consequence of the hypotheses $\Gamma \cup \{\varphi\}$ in
[$\mathrm{K} \oplus \Lambda$](derivable.md), K with the extra axioms $\Lambda$, then $\neg\varphi$
is a local consequence of $\Gamma$ in $\mathrm{K} \oplus \Lambda$, where $\neg\varphi$ abbreviates
$\varphi \to \bot$.

## Sources

- [`Cslib.Modal.Deduces.neg_of_insert`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L265-L266)
