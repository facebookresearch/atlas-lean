/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup
public import Mathlib.Data.Finset.Sum

/-!
# The square planar surface code

Write `L = n + 2` for the side length, so every allowed `L ≥ 2` occurs. Rows of physical
vertices are numbered from zero in Lean (row `y` is row `y + 1` in the picture). The first
and last vertical *edges* are retained even though their outer endpoints are not sites of
the code. Unlike the toric code, no indices wrap around.

## Source

* E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*, §III.B,
  Fig. 5, p. 7, <https://arxiv.org/abs/quant-ph/0110143>.
-/

@[expose] public section

namespace Cslib.CodingTheory.PlanarSurfaceCode

open scoped Matrix

/-- Sites index X checks; the second coordinate runs only over the interior rows. -/
abbrev Site (n : ℕ) := Fin (n + 2) × Fin (n + 1)

/-- Faces index Z checks; the second coordinate includes both boundary strips. -/
abbrev Face (n : ℕ) := Fin (n + 1) × Fin (n + 2)

/-- Horizontal edges on the left of the sum, vertical edges on the right. A vertical edge in
row zero or the last row is a dangling edge. -/
abbrev Edge (n : ℕ) := (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin (n + 2) × Fin (n + 2))

/-- There is one physical qubit per edge: $(n+2)^2 + (n+1)^2$ qubits in all. -/
theorem card_edge (n : ℕ) : Fintype.card (Edge n) = (n + 2) ^ 2 + (n + 1) ^ 2 := by
  simp [Edge, Fintype.card_sum, Fintype.card_prod, pow_two, Nat.add_comm]

/-- Site and face checks each number `L * (L - 1)` for `L = n + 2`. -/
theorem card_checks (n : ℕ) : Fintype.card (Site n) = (n + 2) * (n + 1) ∧
    Fintype.card (Face n) = (n + 2) * (n + 1) := by
  simp [Site, Face, Fintype.card_prod, Nat.mul_comm]

/-- Unit intervals incident to a line vertex. At either endpoint only one interval is incident. -/
def incident {n : ℕ} (x : Fin (n + 2)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => i.castSucc = x ∨ i.succ = x

/-- The two endpoints of the unit interval `i`. -/
def ends {n : ℕ} (i : Fin (n + 1)) : Finset (Fin (n + 2)) := {i.castSucc, i.succ}

/-- Incidence is the same whether tested at the vertex or at the interval. -/
theorem mem_incident_iff {n : ℕ} (x : Fin (n + 2)) (i : Fin (n + 1)) :
    i ∈ incident x ↔ x ∈ ends i := by simp [incident, ends, eq_comm]

/-- The horizontal and vertical edges meeting a site. -/
def star {n : ℕ} (s : Site n) : Finset (Edge n) :=
  ((incident s.1) ×ˢ {s.2}).disjSum ({s.1} ×ˢ ends s.2)

/-- The edges of a face, omitting the absent horizontal edge at a rough boundary. -/
def plaquette {n : ℕ} (f : Face n) : Finset (Edge n) :=
  ({f.1} ×ˢ incident f.2).disjSum (ends f.1 ×ˢ {f.2})

/-- The Z string along a column of vertical edges, between the rough boundaries. -/
def column {n : ℕ} (x : Fin (n + 2)) : Finset (Edge n) :=
  (∅ : Finset (Fin (n + 1) × Fin (n + 1))).disjSum ({x} ×ˢ Finset.univ)

/-- The X string on the vertical edges crossed by a dual path between the smooth boundaries. -/
def cut {n : ℕ} (y : Fin (n + 2)) : Finset (Edge n) :=
  (∅ : Finset (Fin (n + 1) × Fin (n + 1))).disjSum (Finset.univ ×ˢ {y})

/-- Both strings have length `L`. -/
theorem string_lengths {n : ℕ} (x y : Fin (n + 2)) :
    (column x).card = n + 2 ∧ (cut y).card = n + 2 := by simp [column, cut]

/-- The two strings meet at their unique common vertical edge. -/
theorem column_inter_cut {n : ℕ} (x y : Fin (n + 2)) :
    column x ∩ cut y = {Sum.inr (x, y)} := by
  ext e
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [column, cut, Prod.ext_iff, eq_comm]

/-- Binary indicator of an edge set, indexed by qubit number. Edges are numbered by
`Fintype.equivFin`, an unspecified bijection onto `Fin`, so the qubit numbering, and with it
`code`, is fixed only up to a reordering of the qubits. -/
noncomputable def mask {n : ℕ} (s : Finset (Edge n)) :
    Fin (Fintype.card (Edge n)) → ZMod 2 :=
  fun j => if (Fintype.equivFin (Edge n)).symm j ∈ s then 1 else 0

/-- The phase-zero Pauli with X on the star of `s`. -/
noncomputable def siteCheck {n : ℕ} (s : Site n) : PauliGroup (Fintype.card (Edge n)) :=
  ⟨0, mask (star s), 0⟩

/-- The phase-zero Pauli with Z on the boundary of `f`. -/
noncomputable def faceCheck {n : ℕ} (f : Face n) : PauliGroup (Fintype.card (Edge n)) :=
  ⟨0, 0, mask (plaquette f)⟩

/-- A logical Z representative, along a vertical column. -/
noncomputable def logicalZ {n : ℕ} (x : Fin (n + 2)) : PauliGroup (Fintype.card (Edge n)) :=
  ⟨0, 0, mask (column x)⟩

/-- A logical X representative, across the vertical edges of a horizontal cut. -/
noncomputable def logicalX {n : ℕ} (y : Fin (n + 2)) : PauliGroup (Fintype.card (Edge n)) :=
  ⟨0, mask (cut y), 0⟩

/-- The binary dot product of two support masks is the parity of their overlap. -/
theorem mask_dot {n : ℕ} (s t : Finset (Edge n)) :
    mask s ⬝ᵥ mask t = ((s ∩ t).card : ZMod 2) := by
  classical
  let e := Fintype.equivFin (Edge n)
  calc
    _ = ∑ i : Edge n, (if i ∈ s ∩ t then (1 : ZMod 2) else 0) := by
      apply Fintype.sum_equiv e.symm
      intro i
      by_cases hs : e.symm i ∈ s <;> by_cases ht : e.symm i ∈ t <;>
        simp [mask, ← show e = Fintype.equivFin (Edge n) from rfl, hs, ht]
    _ = _ := by
      have hf : Finset.univ.filter (fun i : Edge n => i ∈ s ∩ t) = s ∩ t := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.sum_boole, hf]

private theorem inter_disjSum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a c : Finset α) (b d : Finset β) :
    a.disjSum b ∩ c.disjSum d = (a ∩ c).disjSum (b ∩ d) := by
  ext e
  cases e <;> simp

/-- A site and face meet in two edges when incident and zero otherwise, including at corners. -/
theorem star_inter_plaquette_card {n : ℕ} (s : Site n) (f : Face n) :
    (star s ∩ plaquette f).card = if f.1 ∈ incident s.1 ∧ s.2 ∈ incident f.2 then 2 else 0 := by
  rw [star, plaquette, inter_disjSum, Finset.card_disjSum, Finset.product_inter_product,
    Finset.product_inter_product]
  by_cases hx : f.1 ∈ incident s.1 <;> by_cases hy : s.2 ∈ incident f.2 <;>
    simp [← mem_incident_iff, hx, hy]

private theorem card_ends {n : ℕ} (i : Fin (n + 1)) : (ends i).card = 2 := by
  apply Finset.card_pair
  intro h
  have hval := congrArg Fin.val h
  simp at hval

/-- An endpoint on a line is incident to one interval, and an interior point to two. -/
theorem card_incident {n : ℕ} (x : Fin (n + 2)) :
    (incident x).card = if x = 0 ∨ x = Fin.last (n + 1) then 1 else 2 := by
  by_cases h₀ : x = 0
  · subst x
    have h : incident (0 : Fin (n + 2)) = {0} := by
      apply Finset.ext
      intro i
      simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Nat.succ_ne_zero, or_false]
    simp [h]
  by_cases hlast : x = Fin.last (n + 1)
  · subst x
    have h : incident (Fin.last (n + 1)) = {Fin.last n} := by
      apply Finset.ext
      intro i
      simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      omega
    simp [h]
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero h₀
  let j := x.castPred hlast
  have hj : j.castSucc = x := Fin.castSucc_castPred x hlast
  have hij : i ≠ j := by
    intro he
    have h := (congrArg Fin.val hi).trans (congrArg Fin.val hj).symm
    simp [he] at h
  have hset : incident x = {i, j} := by
    ext t
    simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rw [← hj, Fin.castSucc_inj, hj, ← hi, Fin.succ_inj]
    exact or_comm
  simp [hset, h₀, hlast, hij]

/-- The star has three edges on the smooth boundaries and four in the interior. -/
theorem star_card {n : ℕ} (s : Site n) :
    (star s).card = if s.1 = 0 ∨ s.1 = Fin.last (n + 1) then 3 else 4 := by
  simp [star, card_ends, card_incident]
  split <;> rfl

/-- The plaquette has three edges on the rough boundaries and four in the interior. -/
theorem plaquette_card {n : ℕ} (f : Face n) :
    (plaquette f).card = if f.2 = 0 ∨ f.2 = Fin.last (n + 1) then 3 else 4 := by
  simp [plaquette, card_ends, card_incident]
  split <;> rfl

/-- A vertical column meets a star in its two vertical edges or misses it completely. -/
theorem star_inter_column_card {n : ℕ} (s : Site n) (x : Fin (n + 2)) :
    (star s ∩ column x).card = if s.1 = x then 2 else 0 := by
  rw [star, column, inter_disjSum, Finset.card_disjSum, Finset.product_inter_product]
  by_cases h : s.1 = x <;> simp [h, card_ends]

/-- A horizontal dual cut crosses the two vertical edges of a plaquette or misses it. -/
theorem plaquette_inter_cut_card {n : ℕ} (f : Face n) (y : Fin (n + 2)) :
    (plaquette f ∩ cut y).card = if f.2 = y then 2 else 0 := by
  rw [plaquette, cut, inter_disjSum, Finset.card_disjSum, Finset.product_inter_product]
  by_cases h : f.2 = y <;> simp [h, card_ends]

/-- The column Z string commutes with every X site check. -/
theorem site_commute_logicalZ {n : ℕ} (s : Site n) (x : Fin (n + 2)) :
    Commute (siteCheck s) (logicalZ x) := by
  rw [PauliGroup.commute_iff, PauliGroup.symplecticForm_apply]
  change mask (star s) ⬝ᵥ mask (column x) + (0 : Fin (Fintype.card (Edge n)) → ZMod 2) ⬝ᵥ 0 = 0
  rw [zero_dotProduct, add_zero, mask_dot, star_inter_column_card]
  split <;> decide

/-- The dual X string commutes with every Z face check. -/
theorem logicalX_commute_face {n : ℕ} (y : Fin (n + 2)) (f : Face n) :
    Commute (logicalX y) (faceCheck f) := by
  rw [PauliGroup.commute_iff, PauliGroup.symplecticForm_apply]
  change mask (cut y) ⬝ᵥ mask (plaquette f) + (0 : Fin (Fintype.card (Edge n)) → ZMod 2) ⬝ᵥ 0 = 0
  rw [zero_dotProduct, add_zero, mask_dot, Finset.inter_comm, plaquette_inter_cut_card]
  split <;> decide

/-- The site and face Pauli checks commute for all patch sizes. -/
theorem site_face_commute {n : ℕ} (s : Site n) (f : Face n) :
    Commute (siteCheck s) (faceCheck f) := by
  rw [PauliGroup.commute_iff, PauliGroup.symplecticForm_apply]
  change mask (star s) ⬝ᵥ mask (plaquette f) + (0 : Fin (Fintype.card (Edge n)) → ZMod 2) ⬝ᵥ 0 = 0
  rw [zero_dotProduct, add_zero, mask_dot, star_inter_plaquette_card]
  split <;> decide

/-- The two strings do not commute: the X and Z supports share exactly one qubit. -/
theorem logical_not_commute {n : ℕ} (x y : Fin (n + 2)) :
    ¬ Commute (logicalX y) (logicalZ x) := by
  rw [PauliGroup.commute_iff, PauliGroup.symplecticForm_apply]
  change ¬ mask (cut y) ⬝ᵥ mask (column x) + (0 : Fin (Fintype.card (Edge n)) → ZMod 2) ⬝ᵥ 0 = 0
  rw [zero_dotProduct, add_zero, mask_dot, Finset.inter_comm, column_inter_cut,
    Finset.card_singleton]
  decide

/-- The complete check family, with sites and faces indexed separately from qubits. -/
noncomputable def check {n : ℕ} : Site n ⊕ Face n → PauliGroup (Fintype.card (Edge n)) :=
  Sum.elim siteCheck faceCheck

/-- **Planar surface code.** For side length $L = n + 2$ this is the simultaneous $+1$
eigenspace of the site and face checks on $L^2 + (L - 1)^2$ qubits. The smooth boundaries
truncate the site checks, the rough boundaries truncate the face checks, and the two strings
above run between opposite boundaries as in Dennis et al., §III.B, Fig. 5. The qubits are
numbered by the unspecified bijection `Fintype.equivFin` (see `mask`), so the code is
determined only up to a reordering of the qubits. -/
noncomputable def code (n : ℕ) : Submodule ℂ ((Fin (Fintype.card (Edge n)) → ZMod 2) → ℂ) :=
  let row := fun j => check ((Fintype.equivFin (Site n ⊕ Face n)).symm j)
  StabilizerCode.codeSpace (fun j => (row j).x) (fun j => (row j).z) (fun _ => 1)

/-- Membership in the planar code means every actual site and face operator fixes the state. -/
theorem mem_code_iff {n : ℕ} (ψ : (Fin (Fintype.card (Edge n)) → ZMod 2) → ℂ) :
    ψ ∈ code n ↔ (∀ s : Site n, (siteCheck s).toMatrix *ᵥ ψ = ψ) ∧
      (∀ f : Face n, (faceCheck f).toMatrix *ᵥ ψ = ψ) := by
  let e := Fintype.equivFin (Site n ⊕ Face n)
  have hcheck (i : Site n ⊕ Face n) :
      (check i).toMatrix = CSS.pauli (check i).x (check i).z := by
    cases i <;> simp [check, siteCheck, faceCheck, PauliGroup.toMatrix]
  change (ψ ∈ ⨅ j : Fin (Fintype.card (Site n ⊕ Face n)),
    LinearMap.ker (Matrix.toLin' (StabilizerCode.generator (fun j => (check (e.symm j)).x)
      (fun j => (check (e.symm j)).z) (fun _ => 1) j) - LinearMap.id)) ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, Matrix.toLin'_apply, StabilizerCode.generator, one_smul, ← hcheck]
  constructor
  · intro h
    exact ⟨fun s => by simpa [check] using h (e (Sum.inl s)),
      fun f => by simpa [check] using h (e (Sum.inr f))⟩
  · rintro ⟨hs, hf⟩ j
    cases hi : e.symm j with
    | inl s => exact hs s
    | inr f => exact hf f

end Cslib.CodingTheory.PlanarSurfaceCode
