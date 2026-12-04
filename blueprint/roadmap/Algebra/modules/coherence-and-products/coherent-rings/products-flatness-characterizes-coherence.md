# Product flatness characterizes coherent commutative rings

A commutative ring $R$ is coherent if and only if every set-indexed product of flat $R$-modules is flat.

## Proof sketch

One direction is the coherent product theorem. For the reverse, every copy of the regular module is flat, so the hypothesis gives flatness of $R^A$ for every set $A$. Apply the scalar-power coherence test. Finite or countable products are not substituted for the quantified arbitrary products.

## Depends on

- [coherentR](coherent-ring.md)
- [Finitely generated ideals test flatness](flatness-finitely-generated-ideal-test.md)

## Proof depends on

- [Products of flat modules over a coherent ring are flat](coherent-ring-flat-products.md)
- [The regular semimodule is flat](flatness-regular-semimodule.md)
- [Flat scalar powers force coherence](flat-powers-force-coherence.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21655), 10.90.6,05CZ. The complete source passage and the explicit deduction above supply the proof.
