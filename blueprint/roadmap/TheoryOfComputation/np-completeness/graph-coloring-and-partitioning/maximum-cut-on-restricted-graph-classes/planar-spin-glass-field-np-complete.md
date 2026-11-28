# GROUND STATE OF A PLANAR SPIN GLASS IN A MAGNETIC FIELD is NP-complete

GROUND STATE OF A PLANAR SPIN GLASS IN A MAGNETIC FIELD is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Barahona (1982); Johnson (1983).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GROUND STATE OF A PLANAR SPIN GLASS IN A MAGNETIC FIELD belongs to NP](planar-spin-glass-field-mem-np.md), and [SAT reduces to GROUND STATE OF A PLANAR SPIN GLASS IN A MAGNETIC FIELD](sat-dec-poly-many-one-red-planar-spin-gl.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GROUND STATE OF A PLANAR SPIN GLASS IN A MAGNETIC FIELD as a decision problem](planar-spin-glass-field-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GROUND STATE OF A PLANAR SPIN GLASS IN A MAGNETIC FIELD belongs to NP](planar-spin-glass-field-mem-np.md)
- [SAT reduces to GROUND STATE OF A PLANAR SPIN GLASS IN A MAGNETIC FIELD](sat-dec-poly-many-one-red-planar-spin-gl.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
