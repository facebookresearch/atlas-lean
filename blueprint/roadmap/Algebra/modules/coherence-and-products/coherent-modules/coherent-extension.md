# Extensions of coherent modules are coherent

In a short exact sequence $0\to M_1\to M_2\to M_3\to0$ over a commutative ring, if $M_1$ and $M_3$ are coherent then $M_2$ is coherent.

## Proof sketch

Finite generation follows from the right-exact generation theorem. For a finite submodule $N_2\subset M_2$, its image $N_3\subset M_3$ is finite and coherent, hence finitely presented. The kernel $N_1$ of $N_2\to N_3$ is finite by the finite-kernel lemma for a finitely generated source and finitely presented quotient; viewed in $M_1$ it is coherent and finitely presented. Finite presentation of both ends of the short exact sequence makes $N_2$ finitely presented. This verifies coherence of $M_2$. The kernel carrier is canonically linearly equivalent to the corresponding submodule of $M_1$; transport finite presentation along that equivalence.

## Depends on

- [Coherent modules over a commutative ring](coherent-module.md)

## Proof depends on

- [Finite generation passes through a right-exact pair](finite-generation-right-exact-middle.md)
- [Finite submodules of coherent modules are coherent](finite-submodule-coherence.md)
- [A coherent module is finitely presented](coherent-module-finite-presentation.md)
- [A finite source and finitely presented quotient give a finite kernel](finite-kernel-of-finite-source-fp-quotient.md)
- [Finite presentation of kernel and quotient gives the middle module](finitely-presented-kernel-and-quotient.md)
- [Linear equivalences preserve finite presentation](finite-presentation-linear-equivalence.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21574), 10.90.3(4).
