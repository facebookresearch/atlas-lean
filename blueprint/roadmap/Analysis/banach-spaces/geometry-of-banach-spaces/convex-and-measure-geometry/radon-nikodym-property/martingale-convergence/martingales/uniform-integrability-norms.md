# Uniform integrability of a family of functions

Let \(f_i:\alpha\to E\) be a family of functions on a measure space \((\alpha,\mu)\) with values in a normed additive commutative group, and let \(p\in[0,\infty]\). The family is uniformly integrable if \(\sup_i\operatorname{eLpNorm}_{p,\mu}(f_i)<\infty\) and, for every \(\varepsilon>0\) in \([0,\infty]\), there is \(\delta>0\) such that \(\operatorname{eLpNorm}_{p,\mu|_s}(f_i)\le\varepsilon\) for every \(i\) and every set \(s\) with \(\mu(s)\le\delta\). Here \(\operatorname{eLpNorm}\) denotes the extended \(L^p\) seminorm. The functions and the sets in this definition are not assumed measurable.

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). §1.4 definition preceding Lemma 1.16
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.UniformIntegrable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/UniformIntegrable.lean#L73).
