# Finite irreducible decomposition of an analytic germ

Let $(X,p)$ be a nonempty analytic set germ at $p\in\mathbb C^n$. It is the union of finitely many irreducible analytic germs at $p$, no one of which is contained in another. The representatives and inclusions in this statement are local. It is an existence statement; the general uniqueness proof is not part of the proposition.

## Depends on

- [Reducibility and irreducibility of an analytic set germ](reducibility-of-an-analytic-set-germ.md)
- [Holomorphic Germs At](../../rings-of-convergent-power-series/holomorphic-germs-at.md)

## Proof depends on

- [Vanishing Ideal](../../analytic-nullstellensatz/vanishing-ideal.md): translate $p$ to zero and associate to each germ the ideal of functions vanishing near the base point.
- [Eventually mem zero Set iff of span eq](../../analytic-nullstellensatz/eventually-mem-zero-set-iff-of-span-eq.md): local common zero sets are determined by finite generators. A strict inclusion of analytic subgerms gives a strict reverse inclusion of vanishing ideals, since an equation for the smaller germ fails to vanish on the larger germ arbitrarily close to the base point.
- [A module is Noetherian iff every increasing chain of submodules stabilizes](../../../../../RingTheory/noetherian-and-artinian-rings/noetherian-acc.md): a never-ending branch of successive proper splittings would give an infinite strictly ascending chain of ideals. Each split has only two children, so the process terminates; discard any redundant contained pieces.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.7, Proposition 6.7.3 and proof, p. 194; the Noetherian property used there is Theorem 6.4.1, p. 181. On the ATLAS base the germ-ring instance is `MathlibExt.SeveralComplexVariables.holomorphicGermsAt.instIsNoetherianRing`.
