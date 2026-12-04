# Maps from finite modules to coherent modules have finite kernels

If $f:N\to M$ is linear over a commutative ring, $N$ is finitely generated and $M$ is coherent, then $\ker f$ is finitely generated. The source need not be coherent or finitely presented.

## Proof sketch

The image is finitely generated and is a coherent submodule of $M$, hence finitely presented. Factor $f$ as a surjection onto its image and use the native finite-source/FP-target kernel theorem. The factor map has the same kernel.

## Depends on

- [Coherent modules over a commutative ring](coherent-module.md)
- [fg](../../../../RingTheory/modules/finitely-generated-module.md)

## Proof depends on

- [Finite submodules of coherent modules are coherent](finite-submodule-coherence.md)
- [A coherent module is finitely presented](coherent-module-finite-presentation.md)
- [A finite source and finitely presented quotient give a finite kernel](finite-kernel-of-finite-source-fp-quotient.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21574), 10.90.3(2). The complete source passage and the explicit deduction above supply the proof.
