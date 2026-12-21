/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ReciprocalScaling.Limits
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Three choices of section over the exceptional product
-/

public noncomputable section
open Set Filter Function Topology
namespace Topology.ReciprocalScaling
open scoped Topology.ReciprocalScaling

/-- **Central section.** The orbit `tip` at $u=0$ and `horizontal u` otherwise. -/
@[expose]
def center (u : ℝ) : Orbit := if u = 0 then tip else horizontal u

lemma center_read (u : ℝ) : product (center u) = u := by
  by_cases z : u = 0 <;> simp [center,z,tip_read,horizontal_read]

lemma continuous_center : Continuous center := by
  apply continuous_def.mpr; intro U op
  by_cases z : tip ∈ U
  · have eq : center ⁻¹' U = horizontal ⁻¹' U := by
      ext u; by_cases h : u = 0 <;> simp [center,h,z,(zero_forces op z).1]
    rw [eq]; exact op.preimage continuous_horizontal
  · have eq : center ⁻¹' U = {0}ᶜ ∩ horizontal ⁻¹' U := by
      ext u; by_cases h : u = 0 <;> simp [center,h,z]
    rw [eq]; exact isClosed_singleton.isOpen_compl.inter (op.preimage continuous_horizontal)

lemma determined {s t : ℝ → Orbit} (hs : RightInverse s product) (ht : RightInverse t product)
    (e : s 0 = t 0) : s = t := by
  funext u; by_cases h : u = 0
  · simpa [h] using e
  · have a := nonzero_fiber (q := s u) (by rwa [hs u])
    have b := nonzero_fiber (q := t u) (by rwa [ht u])
    rw [hs u] at a; rw [ht u] at b; exact a.trans b.symm

/-- **Each of the three choices over zero extends to a unique continuous section.**
For the full reciprocal scaling quotient a section agrees with the unique orbit over every
nonzero product. At zero it can choose either punctured-axis orbit or the fixed origin orbit.
All three choices are continuous, and no other section exists.

Source: Derived here in connection with the line action posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.5x, printed p. 158.
-/
theorem classify_sections (s : ℝ → Orbit) : RightInverse s product ↔
    Continuous s ∧ (s = horizontal ∨ s = vertical ∨ s = center) := by
  constructor
  · intro hs; have h := (zero_fiber (s 0)).mp (hs 0)
    rcases h with h|h|h
    · obtain rfl := determined hs horizontal_read h; exact ⟨continuous_horizontal,Or.inl rfl⟩
    · obtain rfl := determined hs vertical_read h; exact ⟨continuous_vertical,Or.inr (Or.inl rfl)⟩
    · obtain rfl := determined hs center_read (by simpa [center] using h)
      exact ⟨continuous_center,Or.inr (Or.inr rfl)⟩
  · rintro ⟨_,rfl|rfl|rfl⟩; exacts [horizontal_read,vertical_read,center_read]

/-- **Continuous sections of the product.** Continuous maps $s:\mathbb R\to$ `Orbit` with
`product` $\circ s=\mathrm{id}$. -/
abbrev Sections := {s : C(ℝ, Orbit) // RightInverse s product}

private def chooseSection : Fin 3 → Sections :=
  ![⟨⟨horizontal,continuous_horizontal⟩,horizontal_read⟩,
    ⟨⟨vertical,continuous_vertical⟩,vertical_read⟩,⟨⟨center,continuous_center⟩,center_read⟩]

lemma section_count : Nat.card Sections = 3 := by
  have inj : Injective chooseSection := by
    intro i j eq; have e := congrArg (fun s : Sections => s.val 0) eq
    clear eq
    have hv : horizontal 0 ≠ vertical 0 := by simp [across]
    have hc := horizontal_tip 0; have vc := vertical_tip 0
    fin_cases i <;> fin_cases j <;> simp [chooseSection,center] at e ⊢ <;> tauto
  have onto : Surjective chooseSection := by
    rintro ⟨s,hs⟩; rcases ((classify_sections s).mp hs).2 with e|e|e
    · use 0; apply Subtype.ext; exact DFunLike.ext' e.symm
    · use 1; apply Subtype.ext; exact DFunLike.ext' e.symm
    · use 2; apply Subtype.ext; exact DFunLike.ext' e.symm
  simpa using (Nat.card_congr (Equiv.ofBijective chooseSection ⟨inj,onto⟩)).symm

lemma no_orbit_section : ¬ ∃ s : C(Orbit, ℝ × ℝ), RightInverse s (fun p => label p.1 p.2) := by
  rintro ⟨s,h⟩; have : T2Space Orbit := T2Space.of_injective_continuous h.injective s.continuous
  exact separation.1 inferInstance

lemma no_free_section : ¬ ∃ s : C(Punctured, FreePlane), RightInverse s freeProjection := by
  rintro ⟨s,h⟩; exact separation.2.2 (T2Space.of_injective_continuous h.injective s.continuous)

end Topology.ReciprocalScaling
