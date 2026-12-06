# Coherence is invariant under linear equivalence

For an $R$-linear equivalence $e:M\simeq_RN$ over a commutative ring, $M$ is coherent if and only if $N$ is coherent.

## Proof sketch

Finite generators transport under $e$. For a finite submodule of $N$, its inverse image under $e$ is a finite submodule of $M$, hence finitely presented when $M$ is coherent. The restricted linear equivalence and invariance of finite presentation under linear equivalence give finite presentation of the original submodule. Apply the same argument to $e^{-1}$.

## Depends on

- [Coherent modules over a commutative ring](coherent-module.md)
- [module](../../module.md)

## Proof depends on

- [Linear equivalences preserve finite presentation](finite-presentation-linear-equivalence.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [Definition 10.90.1](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21548) and [Lemma 10.90.3](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21574), explicit transport deduction.
