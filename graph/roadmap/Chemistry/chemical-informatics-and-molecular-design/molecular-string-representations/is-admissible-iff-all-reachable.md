# Valence masking in sequential graph generation

On a fixed finite set of typed nodes,
initial admissibility is equivalent to admissibility of every state reachable by the corrected
mask, including the zero-step state. Each new single, double, or triple bond must fit both
endpoint residual budgets simultaneously; equivalently, each updated explicit degree is within
its atom-type budget. This applies to any admissible seed, including a typed node set with no
edges. Initial admissibility is necessary because stopping or returning at step zero cannot
repair an inadmissible seed.

Every neighbour passing its mask admits a single bond under the corrected label mask.

The reversed step relation is well founded, so no infinite run exists. Each addition occupies
a previously absent pair, and each stop permanently closes an open node; both resources are
finite. Liu et al., §5.2, fill the remaining valence with single-bonded hydrogens after
termination; `MolecularGraph.saturate_explicitDegree` is that saturation step.

The two-sided order bound is an original correction to the printed label mask, whose target
residual inequality has the opposite direction and does not constrain the source residual.
The relation records allowed choices, independent of their separately normalized sampling
weights, and forgets the processing queue.

## Sources

- Qi Liu, Miltiadis Allamanis, Marc Brockschmidt and Alexander L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule Design*, Advances in Neural Information Processing Systems 31 (2018), §§3 and 5.2, https://arxiv.org/abs/1805.09076v2.
