# Identifiable collection of words

A collection `X : Fin M → Fin N → α` is identifiable
from its length-$L$ reads if every collection `Y : Fin M → Fin N → α` with
`reads L Y = reads L X` is a relabelling of `X`, that is `Y = X ∘ σ` for some permutation `σ` of
`Fin M`.

## Sources

- Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*, arXiv:2201.05029 (2022), Section 2.1 ($X$ is identifiable if $\mathcal R(X) = \mathcal R(X')$ implies $X' \in [X]$).
