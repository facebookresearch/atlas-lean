# Leak removal in linear compartmental models

Bortner–Meshkat Conjecture 5.7 concerns how pharmacokinetic compartment models can be simplified without changing the dimension of their input–output coefficient map.

## What would settle it

Preserve the complete hypotheses: an output-connectable graph, one output, and retained leak set L containing every input and output. Prove equality of coefficient-map image dimensions between the all-leaks model and the L-leaks model, equivalently suitable generic Jacobian ranks. It is not the unrestricted claim that removing any leak preserves identifiability.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status. The supporting open-problem statement is older or its status evidence is incomplete; check later literature before relying on it.

Bortner and Meshkat state this as Conjecture 5.7 and prove it as Theorem 5.8 in the case where the image dimension equals |E| + |In ∪ Out|.

This page records the cited research question and asserts no theorem or present-status certification.

## Proof depends on

- [Parameter subspace for retained compartmental leaks](identifiability-of-linear-compartmental-models/parameter-subspace-for-retained-compartmental-leaks.md)

## Expansion

The [parameter subspace](identifiability-of-linear-compartmental-models/parameter-subspace-for-retained-compartmental-leaks.md) specifies the diagonal constraints imposed when leaks outside $L$ are removed. The [local identifiability criterion](identifiability-of-linear-compartmental-models/local-identifiability-with-leaks-only-at-inputs-and-outputs.md) covers $L=\mathrm{In}\cup\mathrm{Out}$. For arbitrary retained sets $\mathrm{In}\cup\mathrm{Out}\subseteq L\subseteq V$, the path/cycle image-dimension result of Lemma 5.9 and the coefficient-map dimension equality of Theorem 5.8 remain to be expanded under their respective full-dimension hypotheses. Conjecture 5.7 asks for the coefficient-map dimension equality at a general all-leaks image dimension $k$.

## Sources

- Cashous Bortner and Nicolette Meshkat, *Identifiable paths and cycles in linear compartmental models*, arXiv:2010.07203v2 (2021), Conjecture 5.7 and Theorem 5.8. <https://arxiv.org/abs/2010.07203v2>
