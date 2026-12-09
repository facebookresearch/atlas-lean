# The deduction theorem for local modal consequence, forward direction

Let $\Lambda$ and $\Gamma$ be sets of modal formulas and let $\varphi$, $\psi$ be modal formulas. If
$\varphi$ is a local consequence of $\Gamma \cup \{\psi\}$ in
[$\mathbf{K} \oplus \Lambda$](derivable.md), K with the extra axioms $\Lambda$, then
$\psi \to \varphi$ is a local consequence of $\Gamma$ in $\mathbf{K} \oplus \Lambda$.

## Sources

- [`Cslib.Modal.Deduces.imp_of_insert`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L195-L202)
