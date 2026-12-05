# Tensor products preserve extendability

The signed tensor product of two extendable nonnegative rational simplex systems is extendable.

## Proof sketch

Extend a compatible boundary family face by face. The residual value on the next face is zero on its intersections with previously handled faces. Decompose it by the tensor face-kernel lemma. Extend the factors separately while preserving their specified zero faces, using extension from the union of that face with the selected zero faces. Each extended tensor stays zero on all previously handled faces. Subtract, repeat through the finitely many faces, and totalize degreewise.

## Depends on

- [Signed tensor products of simplex cochain systems](signed-tensor-simplex-systems.md)

## Proof depends on

- [Joint face kernels in a tensor product](tensor-face-kernel-decomposition.md)
- [Extending sections from any subsimplicial set](../cochain-systems/extendable-subcomplex-restriction.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983), 1–261 — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Theorem12.37 and Lemmas12.38–12.41, pp159–164.
