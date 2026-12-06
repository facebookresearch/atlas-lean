/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues
public import MathlibExt.Geometry.Manifold.Instances.ComplexTorus
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# A complex torus modulo `z ↦ -z` is homeomorphic to the Riemann sphere

Let `L` be a lattice in `ℂ`. Negation induces an involution of the complex torus `ℂ ⧸ L.lattice`;
the quotient by it, `PeriodPair.NegQuotient L`, is homeomorphic to the Riemann sphere
`OnePoint ℂ` (`PeriodPair.negQuotientHomeomorph`). The homeomorphism is induced by the Weierstrass
function: the class of `z` goes to `℘(z)`, and to `∞` when `z` is a lattice point.

The map is well defined because `℘` is even and `L`-periodic, surjective because `℘` takes every
value (`PeriodPair.exists_weierstrassP_eq`), and injective because, for `z` and `w` off the
lattice, `℘(z) = ℘(w)` only for `w ≡ ±z` (`PeriodPair.weierstrassP_eq_weierstrassP_iff`): the
finite fibres are the classes off the lattice modulo sign, and the fibre over `∞` is the single
lattice class. It is continuous: `℘` is continuous
off the lattice and tends to infinity at lattice points, where it has a pole of order `2`
(`PeriodPair.order_weierstrassP`). A continuous bijection from the compact space `NegQuotient L`
to the Hausdorff space `OnePoint ℂ` is a homeomorphism.

This is a topological statement: the complex manifold structures of the torus and of the Riemann
sphere are not used.

## Main declarations

* `PeriodPair.negSetoid`, `PeriodPair.NegQuotient`.
* `PeriodPair.tendsto_cobounded_weierstrassP`.
* `PeriodPair.weierstrassPOnePoint`, the map into `OnePoint ℂ` equal to `℘` off the lattice and
  to `∞` on it, with
  `PeriodPair.continuous_weierstrassPOnePoint`.
* `PeriodPair.negQuotientHomeomorph : L.NegQuotient ≃ₜ OnePoint ℂ`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Exercise 2.1.8 (global statement, topological
  form).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public noncomputable section

open Filter Topology Set OnePoint

namespace PeriodPair

variable (L : PeriodPair)

/-- The relation `y = ±x` on the complex torus `ℂ ⧸ L.lattice`. -/
def negSetoid : Setoid (ℂ ⧸ L.lattice) where
  r x y := y = x ∨ y = -x
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {x y} h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr (by rw [h, neg_neg])
      trans := fun {x y z} hxy hyz => by
        rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _) }

/-- The quotient of the complex torus `ℂ ⧸ L.lattice` by the involution induced by `z ↦ -z`. -/
abbrev NegQuotient : Type := Quotient L.negSetoid

/-- The Weierstrass function with values in the Riemann sphere: `℘(z)`, or `∞` at lattice
points. -/
def weierstrassPOnePoint (z : ℂ) : OnePoint ℂ :=
  open Classical in if z ∈ L.lattice then ∞ else ((L.weierstrassP z : ℂ) : OnePoint ℂ)

@[simp]
theorem weierstrassPOnePoint_of_mem {z : ℂ} (hz : z ∈ L.lattice) : L.weierstrassPOnePoint z = ∞ :=
  by simp [weierstrassPOnePoint, hz]

theorem weierstrassPOnePoint_of_notMem {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassPOnePoint z = (L.weierstrassP z : OnePoint ℂ) := by
  simp [weierstrassPOnePoint, hz]

theorem weierstrassPOnePoint_add_of_mem {z l : ℂ} (hl : l ∈ L.lattice) :
    L.weierstrassPOnePoint (z + l) = L.weierstrassPOnePoint z := by
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPOnePoint_of_mem hz, L.weierstrassPOnePoint_of_mem (L.lattice.add_mem hz hl)]
  · have hzl : z + l ∉ L.lattice := fun h => hz (by simpa using L.lattice.sub_mem h hl)
    rw [L.weierstrassPOnePoint_of_notMem hz, L.weierstrassPOnePoint_of_notMem hzl,
      show z + l = z + ((⟨l, hl⟩ : L.lattice) : ℂ) from rfl, L.weierstrassP_add_coe]

theorem weierstrassPOnePoint_neg (z : ℂ) :
    L.weierstrassPOnePoint (-z) = L.weierstrassPOnePoint z := by
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPOnePoint_of_mem hz, L.weierstrassPOnePoint_of_mem (L.lattice.neg_mem hz)]
  · have hz' : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
    rw [L.weierstrassPOnePoint_of_notMem hz, L.weierstrassPOnePoint_of_notMem hz',
      L.weierstrassP_neg]

/-- Near a lattice point, `℘` tends to infinity, since it has a pole of order `2` there. -/
theorem tendsto_cobounded_weierstrassP {l : ℂ} (hl : l ∈ L.lattice) :
    Tendsto L.weierstrassP (𝓝[≠] l) (Bornology.cobounded ℂ) :=
  tendsto_cobounded_of_meromorphicOrderAt_neg (by rw [L.order_weierstrassP l hl]; decide)

/-- Near a lattice point `l`, `|℘(z)| → ∞`. -/
theorem tendsto_norm_weierstrassP_atTop {l : ℂ} (hl : l ∈ L.lattice) :
    Tendsto (fun z => ‖L.weierstrassP z‖) (𝓝[≠] l) atTop :=
  tendsto_norm_atTop_iff_cobounded.2 (L.tendsto_cobounded_weierstrassP hl)

/-- The Weierstrass function with values in the Riemann sphere is continuous. -/
theorem continuous_weierstrassPOnePoint : Continuous L.weierstrassPOnePoint := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ L.lattice
  · -- at a lattice point, `℘` tends to `∞`
    rw [ContinuousAt, L.weierstrassPOnePoint_of_mem hz, ← nhdsNE_sup_pure z, tendsto_sup]
    refine ⟨?_, ?_⟩
    swap
    · rw [tendsto_pure_left]
      intro s hs
      rw [L.weierstrassPOnePoint_of_mem hz]
      exact mem_of_mem_nhds hs
    have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice := by
      have h := L.isDiscrete_lattice
      rw [isDiscrete_iff_nhdsNE] at h
      have h' := h z hz
      rw [inf_principal_eq_bot] at h'
      exact h'
    have hco : Tendsto (L.weierstrassP) (𝓝[≠] z) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact L.tendsto_cobounded_weierstrassP hz
    refine (tendsto_coe_infty.comp hco).congr' ?_
    filter_upwards [hnot] with w hw
    exact (L.weierstrassPOnePoint_of_notMem hw).symm
  · -- off the lattice, `℘` is continuous
    have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
    have hc : ContinuousAt L.weierstrassP z :=
      (L.differentiableOn_weierstrassP.differentiableAt (hopen.mem_nhds hz)).continuousAt
    refine ((continuous_coe.continuousAt.comp hc).congr ?_)
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact (L.weierstrassPOnePoint_of_notMem hw).symm

/-- The Weierstrass function on the complex torus, with values in the Riemann sphere. -/
def torusWeierstrassP : ℂ ⧸ L.lattice → OnePoint ℂ :=
  Quotient.lift L.weierstrassPOnePoint fun a b h => by
    have h' : a - b ∈ L.lattice := (Submodule.quotientRel_def _).1 h
    rw [show a = b + (a - b) by ring, L.weierstrassPOnePoint_add_of_mem h']

@[simp]
theorem torusWeierstrassP_mk (z : ℂ) :
    L.torusWeierstrassP (Submodule.Quotient.mk z) = L.weierstrassPOnePoint z :=
  rfl

theorem continuous_torusWeierstrassP : Continuous L.torusWeierstrassP :=
  L.continuous_weierstrassPOnePoint.quotient_lift _

theorem torusWeierstrassP_neg (x : ℂ ⧸ L.lattice) :
    L.torusWeierstrassP (-x) = L.torusWeierstrassP x := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [← Submodule.Quotient.mk_neg, torusWeierstrassP_mk, torusWeierstrassP_mk,
      weierstrassPOnePoint_neg]

/-- The map from the quotient of the torus by `z ↦ -z` to the Riemann sphere induced by `℘`. -/
def negQuotientWeierstrassP : L.NegQuotient → OnePoint ℂ :=
  Quotient.lift L.torusWeierstrassP fun x y h => by
    rcases h with rfl | rfl
    · rfl
    · exact (L.torusWeierstrassP_neg x).symm

theorem continuous_negQuotientWeierstrassP : Continuous L.negQuotientWeierstrassP :=
  L.continuous_torusWeierstrassP.quotient_lift _

theorem negQuotientWeierstrassP_bijective : Function.Bijective L.negQuotientWeierstrassP := by
  constructor
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h x =>
    induction q using Quotient.inductionOn with
    | h y =>
    induction x using Submodule.Quotient.induction_on with
    | H z =>
    induction y using Submodule.Quotient.induction_on with
    | H w =>
    change L.weierstrassPOnePoint z = L.weierstrassPOnePoint w at hpq
    apply Quotient.sound
    change Submodule.Quotient.mk w = Submodule.Quotient.mk z ∨
      Submodule.Quotient.mk w = -Submodule.Quotient.mk z
    rw [← Submodule.Quotient.mk_neg, Submodule.Quotient.eq, Submodule.Quotient.eq, sub_neg_eq_add]
    by_cases hz : z ∈ L.lattice <;> by_cases hw : w ∈ L.lattice
    · exact Or.inl (L.lattice.sub_mem hw hz)
    · rw [L.weierstrassPOnePoint_of_mem hz, L.weierstrassPOnePoint_of_notMem hw] at hpq
      exact absurd hpq.symm (coe_ne_infty _)
    · rw [L.weierstrassPOnePoint_of_notMem hz, L.weierstrassPOnePoint_of_mem hw] at hpq
      exact absurd hpq (coe_ne_infty _)
    · rw [L.weierstrassPOnePoint_of_notMem hz, L.weierstrassPOnePoint_of_notMem hw] at hpq
      exact (L.weierstrassP_eq_weierstrassP_iff hz hw).1 (coe_injective hpq)
  · intro p
    induction p using OnePoint.rec with
    | infty =>
      exact ⟨Quotient.mk _ (Submodule.Quotient.mk 0),
        L.weierstrassPOnePoint_of_mem L.lattice.zero_mem⟩
    | coe c =>
      obtain ⟨z, hz, hzc⟩ := L.exists_weierstrassP_eq c
      exact ⟨Quotient.mk _ (Submodule.Quotient.mk z),
        (L.weierstrassPOnePoint_of_notMem hz).trans (by rw [hzc])⟩

/-- **A complex torus modulo `z ↦ -z` is homeomorphic to the Riemann sphere**, through the
Weierstrass function: the class of `z` goes to `℘(z)`, and to `∞` when `z` is a lattice point. -/
def negQuotientHomeomorph : L.NegQuotient ≃ₜ OnePoint ℂ :=
  L.continuous_negQuotientWeierstrassP.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ L.negQuotientWeierstrassP_bijective)

@[simp]
theorem negQuotientHomeomorph_mk (z : ℂ) :
    L.negQuotientHomeomorph (Quotient.mk _ (Submodule.Quotient.mk z)) =
      L.weierstrassPOnePoint z :=
  rfl

end PeriodPair
