/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Monod–Wyman–Changeux concerted allosteric model

A single conformation is shared by all sites of an oligomer, and occupancy is represented
by a subset of the sites. The model specifies relative microstate and ligation-count weights
and keeps the conformational and binding observables separate.
-/

namespace Domains.Biology.Biochemistry.ConcertedAllostericModel
open scoped NNReal

/-- **Monod–Wyman–Changeux concerted allosteric model.** There are $n\ge 1$ identical ligand sites
and two conformations of the whole oligomer, relaxed $R$ and tense $T$, with intrinsic dissociation
constants $K_R,K_T>0$, and an unliganded equilibrium constant $L>0$. The unliganded conformational
free energies are $\varepsilon_R,\varepsilon_T$, and
$\beta>0$ is inverse thermal energy. The unliganded $T$-to-$R$ ratio is
$L=\exp(-\beta(\varepsilon_T-\varepsilon_R))$.

A microstate has one conformation for the entire oligomer (`true` for relaxed $R$, `false`
for tense $T$) and a subset of occupied sites. At every nonnegative free ligand concentration
$x$, put $\alpha=x/K_R$ and $c=K_R/K_T$. Within each conformation the sites bind independently:
with $i$ occupied sites, the relative microstate weights are $\alpha^i$ in $R$ and
$L(c\alpha)^i$ in $T$, relative to the unliganded $R$ weight $1$.

For $0\le i\le n$, the species weights are $\binom{n}{i}\alpha^i$ in $R$ and
$L\binom{n}{i}(c\alpha)^i$ in $T$.

The partition function is $Z=(1+\alpha)^n+L(1+c\alpha)^n$. The relaxed fraction is
$(1+\alpha)^n/Z$. Fractional saturation is the separate observable

$$
Y = \frac{\alpha(1+\alpha)^{n-1}+Lc\alpha(1+c\alpha)^{n-1}}{Z}.
$$

The definition imposes no activity readout; identifying the relaxed fraction with fractional
activity requires taking $R$ to be active and $T$ inactive.

Sources: M. I. Stefan and N. Le Novère, *Cooperative binding*, PLoS Comput. Biol. 9(6),
e1003106 (2013), "The MWC Model", pp. 3–4, https://doi.org/10.1371/journal.pcbi.1003106;
S. Marzen, H. G. Garcia and R. Phillips, *Statistical mechanics of Monod–Wyman–Changeux
(MWC) models*, J. Mol. Biol. 425(9), 1433–1460 (2013), "States and weights in the MWC setting",
Eqs. (2), (4)–(5) and Fig. 2(c), https://doi.org/10.1016/j.jmb.2013.03.013. The species
weights are derived here. -/
@[expose] public def IsConcertedMWCModel (n : ℕ) (L KR KT β εR εT : ℝ)
    (weight : ℝ≥0 → Bool → Finset (Fin n) → ℝ)
    (speciesWeight : ℝ≥0 → Bool → Fin (n + 1) → ℝ)
    (partition relaxedFraction saturation : ℝ≥0 → ℝ) : Prop :=
  1 ≤ n ∧ 0 < L ∧ 0 < KR ∧ 0 < KT ∧ 0 < β ∧
    L = Real.exp (-(β * (εT - εR))) ∧
    ∀ x : ℝ≥0,
      let α := (x : ℝ) / KR
      let c := KR / KT
      let r := (1 + α) ^ n
      let z := r + L * (1 + c * α) ^ n
      (∀ I, weight x true I = α ^ I.card ∧ weight x false I = L * (c * α) ^ I.card) ∧
        (∀ i : Fin (n + 1),
          speciesWeight x true i = (n.choose i.val : ℝ) * α ^ i.val ∧
            speciesWeight x false i = L * (n.choose i.val : ℝ) * (c * α) ^ i.val) ∧
        partition x = z ∧
        relaxedFraction x = r / z ∧
        saturation x = (α * (1 + α) ^ (n - 1) + L * c * α * (1 + c * α) ^ (n - 1)) / z

end Domains.Biology.Biochemistry.ConcertedAllostericModel
