# Coherence satisfies two out of three in a short exact sequence

For a short exact sequence of modules over a commutative ring, if any two of its three terms are coherent, then the remaining term is coherent.

## Proof sketch

The ends-to-middle case is extension closure. The middle-and-right case is kernel closure. The left-and-middle case is the coherent quotient result, since the kernel is the image of the finitely generated left term.

## Depends on

- [Coherent modules over a commutative ring](coherent-module.md)

## Proof depends on

- [Extensions of coherent modules are coherent](coherent-extension.md)
- [Kernels of maps of coherent modules are coherent](coherent-kernel.md)
- [Coherence descends through a surjection with finite kernel](coherent-quotient-finite-kernel.md)
- [Coherence is invariant under linear equivalence](coherence-linear-equivalence.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21574), 10.90.3(4). The complete source passage and the explicit deduction above supply the proof.
