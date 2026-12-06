# Uniform integrability of normed-group-valued families

Let \(\mu\) be any measure, \(p\in[0,\infty]\), and \((f_i)_{i\in I}\) any family of functions taking values in a normed additive commutative group. The family is uniformly integrable at exponent \(p\) if the supremum of the extended \(L^p(\mu)\) seminorms of its members is finite and \(\sup_{i\in I,\ S\subseteq\Omega,\ \mu(S)\le\delta}\lVert f_i\rVert_{L^p(\mu|_S)}\to0\) as \(\delta\to0\). The supremum uses all sets \(S\) and the restriction of \(\mu\) to \(S\); the definition includes no separate measurability hypothesis.

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). §1.4 definition preceding Lemma 1.16
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.UniformIntegrable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/UniformIntegrable.lean#L72).
