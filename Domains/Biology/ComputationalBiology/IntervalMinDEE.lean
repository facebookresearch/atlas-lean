/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Interval MinDEE pruning for continuous rotamers

Protein design with continuous rotamers, after Gainza, Roberts and Donald. A design system has
residue positions `i : Fin n`, each with a type `Rot i` of rotamers. A continuous rotamer `r` at
position `i` is a voxel `voxel i r` of side-chain dihedral angles (points of a type `Dih i`) that
contains a modal conformation `modal i r`. A conformation of a rotamer assignment `a` (one rotamer
per position) puts the side chain at each position inside the voxel of its rotamer, and its energy
is pairwise decomposable: the template energy $E_t$, plus an internal energy for each position,
plus a pairwise energy for each pair of positions $i < j$. The energy $E(a)$ of the assignment is
the infimum of this energy over all its conformations, which is the minimized energy whenever the
minimum is attained.

* **Lower bounds**: $E^-(i_r)$ and $E^-(i_r, j_s)$ are the infima of the internal energy over one
  voxel and of the pairwise energy over a pair of voxels, with no other side chain present
  (`selfLower`, `pairLower`), and
  $E^-(a) = E_t + \sum_i E^-(i_{a_i}) + \sum_{i<j} E^-(i_{a_i}, j_{a_j})$ (`lowerEnergy`).
* **Interval term**: $I = E(g) - E^-(a^*)$ for a minimizer $g$ of $E$ (the minGMEC) and a minimizer
  $a^*$ of $E^-$ (`interval`).
* **iMinDEE criterion** for rotamers $r$ and $t$ at position $i$ and a value $I'$:
  $E^-(i_t) + \sum_{j \ne i} \max_s E^-(i_t, j_s) <
  E^-(i_r) + \sum_{j \ne i} \min_s E^-(i_r, j_s) - I'$ (`IMinDEECriterion`); a rotamer is pruned at
  $I'$ when the criterion holds against some other rotamer, and the surviving assignments use no
  pruned rotamer (`IsPruned`, `survivors`).
* **A\* search**: an enumeration of the surviving assignments in nondecreasing order of $E^-$ that
  minimizes them in turn and stops at the end of the list or once the next lower bound is at least
  the best minimized energy found (`IsAStarSearch`).
* **Rigid rotamers**: the energies at the modal conformations (`rigidSelf`, `rigidPair`,
  `rigidEnergy`) and the classical dead-end elimination condition of Desmet et al.
  (`desmetCriterion`).

## Main results

Here $g$ is a minGMEC (a minimizer of $E$) and $a^*$ a minimizer of $E^-$, both over all rotamer
assignments; every statement that involves the criterion, pruning, searches or the Desmet
condition assumes finitely many rotamers, at least one, at each position.

* `lowerEnergy_le_energy`: $E^-(a) \le E(a)$ for every assignment; `interval_nonneg`: $I \ge 0$.
* `lowerEnergy_update_sub`: replacing the rotamer at position $i$ changes $E^-$ only through the
  terms that involve $i$.
* `apply_ne_of_iMinDEECriterion` (iMinDEE, Proposition 1): if the criterion holds for $r$ and $t$
  at position $i$ with some $I' \ge E(g') - E^-(a^*)$, for any assignment $g'$, then $g'$ does not
  use $r$ at $i$; in particular, for every $I' \ge I$, no minGMEC uses a rotamer the criterion
  prunes (`mem_survivors`). `ne_of_iMinDEECriterion`: for $I' \ge 0$ the criterion forces
  $r \ne t$.
* `interval_le_interval`: $I \le I_1 = E(b) - E^-(a^*)$ for every assignment $b$.
* `gem_stop`, `gem_second_search` (greedy estimation of minimization, Proposition 2): if $b$
  minimizes $E$ over the assignments surviving pruning at a guess $I_0$ and $I_1 \le I_0$, then
  $I \le I_0$, every minGMEC survives that pruning, and $b$ is a minGMEC; for any $b$, pruning at
  $I_1$ keeps every minGMEC, a best surviving assignment exists, and each one is a minGMEC.
* `IsAStarSearch.isMinOn`, `exists_isAStarSearch`: an A\* search returns a surviving assignment
  of least energy, and one exists whenever some assignment survives.
* `lowerEnergy_eq_energy`, `interval_eq_zero`, `iMinDEECriterion_interval_iff`,
  `apply_ne_of_desmetCriterion`: when every voxel is the point of its modal conformation,
  $E^- = E$, $I = 0$, the criterion with $I' = I$ is the Desmet condition on the rigid energies,
  and that condition prunes no rotamer of a rigid global minimum energy conformation.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsections "Rigid DEE criterion", "MinDEE", "MinDEE/A*", "Interval MinDEE" and
"Greedy estimation of a good approximation for I", Equations (1)-(8), Propositions 1 and 2, and
Supporting Information, Text S1.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.IntervalMinDEE

open Finset Function

variable {n : ℕ} {Rot : Fin n → Type*} {Dih : Fin n → Type*}

/-- **Rotamer assignment.** A rotamer assignment (rotamer vector) $a = (a_1, \dots, a_n)$ picks one
rotamer $a_i$ of `Rot i` at each residue position `i : Fin n`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Rigid DEE criterion". -/
abbrev Assignment (Rot : Fin n → Type*) := ∀ i, Rot i

/-- **Desmet dead-end elimination condition.** For tables of internal energies $E(i_r)$ (`E₁`) and
pairwise energies $E(i_r, j_s)$ (`E₂`) of rigid rotamers, with finitely many rotamers at each
position, at least one, rotamers $r$ and $t$ at position $i$ satisfy
$E(i_t) + \sum_{j \ne i} \max_s E(i_t, j_s) < E(i_r) + \sum_{j \ne i} \min_s E(i_r, j_s)$, the
maximum and minimum running over the rotamers $s$ at position $j$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Rigid DEE criterion", Equation (2). -/
def desmetCriterion [∀ i, Fintype (Rot i)] [∀ i, Nonempty (Rot i)] (E₁ : ∀ i, Rot i → ℝ)
    (E₂ : ∀ i, Rot i → ∀ j, Rot j → ℝ) (i : Fin n) (r t : Rot i) : Prop :=
  E₁ i t + ∑ j ∈ univ.erase i, univ.sup' univ_nonempty (E₂ i t j) <
    E₁ i r + ∑ j ∈ univ.erase i, univ.inf' univ_nonempty (E₂ i r j)

/-- **Continuous-rotamer design system.** Residue positions `i : Fin n`, each with rotamers
`Rot i` and side-chain dihedral angles in `Dih i`. Each rotamer `r` at position `i` is a voxel
`voxel i r` of dihedral angles that contains its modal conformation `modal i r`. The energy of a
conformation is built from a template energy $E_t$ (`templateEnergy`), an internal energy
`internalEnergy i r x` of rotamer `r` at position `i` with dihedrals `x`, and a pairwise energy
`pairEnergy i r j s x y` of rotamer `r` at position `i` with dihedrals `x` and rotamer `s` at
position `j` with dihedrals `y`. The pairwise energy does not depend on the order of the two
residues, and each energy is bounded below on its voxels, so that its infimum there is a lower
bound.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsections "Rigid DEE criterion", "MinDEE" and "Interval MinDEE". -/
structure ContinuousRotamerSystem (Rot : Fin n → Type*) (Dih : Fin n → Type*) where
  /-- The voxel of side-chain dihedral angles of rotamer `r` at position `i`. -/
  voxel : ∀ i, Rot i → Set (Dih i)
  /-- The modal conformation of rotamer `r` at position `i`. -/
  modal : ∀ i, Rot i → Dih i
  /-- Each voxel contains its modal conformation. -/
  modal_mem_voxel : ∀ i r, modal i r ∈ voxel i r
  /-- The template energy $E_t$ of the backbone and of the residues that do not move. -/
  templateEnergy : ℝ
  /-- The internal energy of rotamer `r` at position `i` with side-chain dihedrals `x`. -/
  internalEnergy : ∀ i, Rot i → Dih i → ℝ
  /-- The pairwise energy of rotamer `r` at position `i` with dihedrals `x` and rotamer `s` at
  position `j` with dihedrals `y`. -/
  pairEnergy : ∀ i, Rot i → ∀ j, Rot j → Dih i → Dih j → ℝ
  /-- The pairwise energy is symmetric in its two residues. -/
  pairEnergy_comm : ∀ i r j s x y, pairEnergy i r j s x y = pairEnergy j s i r y x
  /-- The internal energy of a rotamer is bounded below on its voxel. -/
  bddBelow_internalEnergy : ∀ i r, BddBelow (internalEnergy i r '' voxel i r)
  /-- The pairwise energy of two rotamers is bounded below on the product of their voxels. -/
  bddBelow_pairEnergy :
    ∀ i r j s, BddBelow (Set.image2 (pairEnergy i r j s) (voxel i r) (voxel j s))

namespace ContinuousRotamerSystem

variable (S : ContinuousRotamerSystem Rot Dih)

/-- **Conformations inside the voxels of an assignment.** The conformations `χ` (side-chain
dihedrals `χ i : Dih i` at every position) with `χ i` in the voxel of the rotamer `a i` at every
position `i`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
def conformations (a : Assignment Rot) : Set (∀ i, Dih i) :=
  Set.univ.pi fun i => S.voxel i (a i)

/-- **Pairwise-decomposable energy of a conformation.** For an assignment $a$ and dihedrals $\chi$,
$E_t + \sum_i E(i_{a_i}, \chi_i) + \sum_{i < j} E(i_{a_i}, j_{a_j}, \chi_i, \chi_j)$ with the
internal and pairwise energies of the system.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Rigid DEE criterion", Equation (1), and subsection "MinDEE". -/
def conformationEnergy (a : Assignment Rot) (χ : ∀ i, Dih i) : ℝ :=
  S.templateEnergy + ∑ i, S.internalEnergy i (a i) (χ i) +
    ∑ i, ∑ j ∈ Ioi i, S.pairEnergy i (a i) j (a j) (χ i) (χ j)

/-- **Minimized energy of an assignment.** $E(a)$, the infimum of the conformation energy of the
assignment $a$ over all conformations inside its voxels.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsections "MinDEE" and "Interval MinDEE". -/
noncomputable def energy (a : Assignment Rot) : ℝ :=
  sInf (S.conformationEnergy a '' S.conformations a)

/-- **Lower bound on the internal energy of a continuous rotamer.** $E^-(i_r)$, the infimum of the
internal energy of rotamer `r` at position `i` over its voxel.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsections "MinDEE" and "Interval MinDEE". -/
noncomputable def selfLower (i : Fin n) (r : Rot i) : ℝ :=
  sInf (S.internalEnergy i r '' S.voxel i r)

/-- **Lower bound on the pairwise energy of two continuous rotamers.** $E^-(i_r, j_s)$, the infimum
of the pairwise energy of rotamer `r` at position `i` and rotamer `s` at position `j` over the
product of their voxels, with no other side chain present.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsections "MinDEE" and "Interval MinDEE". -/
noncomputable def pairLower (i : Fin n) (r : Rot i) (j : Fin n) (s : Rot j) : ℝ :=
  sInf (Set.image2 (S.pairEnergy i r j s) (S.voxel i r) (S.voxel j s))

/-- **Lower energy bound of an assignment.**
$E^-(a) = E_t + \sum_i E^-(i_{a_i}) + \sum_{i < j} E^-(i_{a_i}, j_{a_j})$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE", Equation (4). -/
noncomputable def lowerEnergy (a : Assignment Rot) : ℝ :=
  S.templateEnergy + ∑ i, S.selfLower i (a i) + ∑ i, ∑ j ∈ Ioi i, S.pairLower i (a i) j (a j)

/-- **The internal-energy bound is below the voxel's energies.** $E^-(i_r)$ is at most the internal
energy of rotamer `r` at position `i` at every point `x` of its voxel.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem selfLower_le {i : Fin n} {r : Rot i} {x : Dih i} (hx : x ∈ S.voxel i r) :
    S.selfLower i r ≤ S.internalEnergy i r x :=
  csInf_le (S.bddBelow_internalEnergy i r) (Set.mem_image_of_mem _ hx)

/-- **The internal-energy bound is the greatest lower bound.** Every real `c` at most the internal
energy of rotamer `r` at position `i` at every point of its voxel is at most $E^-(i_r)$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem le_selfLower {i : Fin n} {r : Rot i} {c : ℝ}
    (h : ∀ x ∈ S.voxel i r, c ≤ S.internalEnergy i r x) : c ≤ S.selfLower i r :=
  le_csInf ⟨_, Set.mem_image_of_mem _ (S.modal_mem_voxel i r)⟩ (by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx)

/-- **An attained minimum is the internal-energy bound.** If `x` lies in the voxel of rotamer `r` at
position `i` and minimizes the internal energy over that voxel, then $E^-(i_r)$ is the internal
energy at `x`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem selfLower_eq_of_isMinOn {i : Fin n} {r : Rot i} {x : Dih i} (hx : x ∈ S.voxel i r)
    (h : IsMinOn (S.internalEnergy i r) (S.voxel i r) x) :
    S.selfLower i r = S.internalEnergy i r x :=
  le_antisymm (S.selfLower_le hx) (S.le_selfLower fun y hy => isMinOn_iff.mp h y hy)

/-- **The pairwise-energy bound is below the voxels' energies.** $E^-(i_r, j_s)$ is at most the
pairwise energy of rotamer `r` at position `i` and rotamer `s` at position `j` at every point `x` of
the voxel of `r` and every point `y` of the voxel of `s`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem pairLower_le {i j : Fin n} {r : Rot i} {s : Rot j} {x : Dih i} {y : Dih j}
    (hx : x ∈ S.voxel i r) (hy : y ∈ S.voxel j s) :
    S.pairLower i r j s ≤ S.pairEnergy i r j s x y :=
  csInf_le (S.bddBelow_pairEnergy i r j s) (Set.mem_image2_of_mem hx hy)

/-- **The pairwise-energy bound is the greatest lower bound.** Every real `c` at most the pairwise
energy of rotamer `r` at position `i` and rotamer `s` at position `j` at every pair of points of
their voxels is at most $E^-(i_r, j_s)$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem le_pairLower {i j : Fin n} {r : Rot i} {s : Rot j} {c : ℝ}
    (h : ∀ x ∈ S.voxel i r, ∀ y ∈ S.voxel j s, c ≤ S.pairEnergy i r j s x y) :
    c ≤ S.pairLower i r j s :=
  le_csInf ⟨_, Set.mem_image2_of_mem (S.modal_mem_voxel i r) (S.modal_mem_voxel j s)⟩ (by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy)

/-- **An attained minimum is the pairwise-energy bound.** If `x` lies in the voxel of rotamer `r`
at position `i`, `y` in the voxel of rotamer `s` at position `j`, and the pairwise energy at
`(x, y)` is at most its value at every pair of points of the two voxels, then $E^-(i_r, j_s)$ is the
pairwise energy at `(x, y)`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE". -/
theorem pairLower_eq_of_le {i j : Fin n} {r : Rot i} {s : Rot j} {x : Dih i} {y : Dih j}
    (hx : x ∈ S.voxel i r) (hy : y ∈ S.voxel j s)
    (h : ∀ x' ∈ S.voxel i r, ∀ y' ∈ S.voxel j s,
      S.pairEnergy i r j s x y ≤ S.pairEnergy i r j s x' y') :
    S.pairLower i r j s = S.pairEnergy i r j s x y :=
  le_antisymm (S.pairLower_le hx hy) (S.le_pairLower h)

/-- **The pairwise-energy bound is symmetric.** $E^-(i_r, j_s) = E^-(j_s, i_r)$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, Supporting
Information, Text S1 (proof of Proposition 1). -/
theorem pairLower_comm (i : Fin n) (r : Rot i) (j : Fin n) (s : Rot j) :
    S.pairLower i r j s = S.pairLower j s i r := by
  unfold pairLower
  rw [Set.image2_swap]
  congr 1
  ext z
  simp only [Set.mem_image2]
  constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;>
    exact ⟨x, hx, y, hy, S.pairEnergy_comm _ _ _ _ _ _⟩

/-- **The modal conformation lies inside the voxels.** The conformation that puts every position
`i` at the modal conformation of the rotamer `a i` is a conformation of the assignment `a`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem modal_mem_conformations (a : Assignment Rot) :
    (fun i => S.modal i (a i)) ∈ S.conformations a :=
  fun i _ => S.modal_mem_voxel i (a i)

/-- **The lower energy bound is below every conformation energy.** For every conformation `χ`
inside the voxels of the assignment `a`, $E^-(a)$ is at most the energy of `χ`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE", Equations (3) and (4). -/
theorem lowerEnergy_le_conformationEnergy {a : Assignment Rot} {χ : ∀ i, Dih i}
    (hχ : χ ∈ S.conformations a) : S.lowerEnergy a ≤ S.conformationEnergy a χ := by
  unfold lowerEnergy conformationEnergy
  gcongr with i _ i _ j _
  · exact S.selfLower_le (hχ i (Set.mem_univ i))
  · exact S.pairLower_le (hχ i (Set.mem_univ i)) (hχ j (Set.mem_univ j))

/-- **The lower energy bound is below the minimized energy.** $E^-(a) \le E(a)$ for every rotamer
assignment `a`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE", Equations (3) and (4). -/
theorem lowerEnergy_le_energy (a : Assignment Rot) : S.lowerEnergy a ≤ S.energy a :=
  le_csInf ⟨_, Set.mem_image_of_mem _ (S.modal_mem_conformations a)⟩ (by
    rintro _ ⟨χ, hχ, rfl⟩
    exact S.lowerEnergy_le_conformationEnergy hχ)

/-- **The minimized energy is below every conformation energy.** For every conformation `χ` inside
the voxels of the assignment `a`, $E(a)$ is at most the energy of `χ`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem energy_le_conformationEnergy {a : Assignment Rot} {χ : ∀ i, Dih i}
    (hχ : χ ∈ S.conformations a) : S.energy a ≤ S.conformationEnergy a χ :=
  csInf_le ⟨S.lowerEnergy a, by
    rintro _ ⟨χ, hχ, rfl⟩
    exact S.lowerEnergy_le_conformationEnergy hχ⟩ (Set.mem_image_of_mem _ hχ)

/-- **An attained minimum is the minimized energy.** If the conformation `χ` lies inside the voxels
of the assignment `a` and minimizes the conformation energy of `a` over all such conformations,
then $E(a)$ is the energy of `χ`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem energy_eq_of_isMinOn {a : Assignment Rot} {χ : ∀ i, Dih i} (hχ : χ ∈ S.conformations a)
    (h : IsMinOn (S.conformationEnergy a) (S.conformations a) χ) :
    S.energy a = S.conformationEnergy a χ :=
  le_antisymm (S.energy_le_conformationEnergy hχ)
    (le_csInf ⟨_, Set.mem_image_of_mem _ hχ⟩ (by
      rintro _ ⟨χ', hχ', rfl⟩
      exact isMinOn_iff.mp h χ' hχ'))

section Criterion

variable [∀ i, Fintype (Rot i)] [∀ i, Nonempty (Rot i)]

/-- **iMinDEE pruning criterion.** With finitely many rotamers at each position, at least one,
rotamers $r$ and $t$ at position $i$ and a real $I'$ satisfy
$E^-(i_t) + \sum_{j \ne i} \max_s E^-(i_t, j_s) <
E^-(i_r) + \sum_{j \ne i} \min_s E^-(i_r, j_s) - I'$, the maximum and minimum running over the
rotamers $s$ at position $j$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE", Equation (7). -/
def IMinDEECriterion (i : Fin n) (r t : Rot i) (I' : ℝ) : Prop :=
  S.selfLower i t + ∑ j ∈ univ.erase i, univ.sup' univ_nonempty (S.pairLower i t j) <
    S.selfLower i r + ∑ j ∈ univ.erase i, univ.inf' univ_nonempty (S.pairLower i r j) - I'

/-- **Rotamer pruned by iMinDEE.** With finitely many rotamers at each position, at least one,
rotamer `r` at position `i` is pruned at the real $I'$ when the iMinDEE criterion holds for `r`
and some other rotamer `t ≠ r` at position `i`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE", Equation (7) and Proposition 1. -/
def IsPruned (I' : ℝ) (i : Fin n) (r : Rot i) : Prop :=
  ∃ t, t ≠ r ∧ S.IMinDEECriterion i r t I'

/-- **Assignments surviving iMinDEE pruning.** With finitely many rotamers at each position, at
least one, the rotamer assignments that use, at no position, a rotamer pruned at the real $I'$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Greedy estimation of a good approximation for I". -/
def survivors (I' : ℝ) : Set (Assignment Rot) :=
  {a | ∀ i, ¬ S.IsPruned I' i (a i)}

end Criterion

/-- **Interval term.** $E(g) - E^-(a^*)$ for rotamer assignments $g$ and $a^*$; with $g$ a
minGMEC (a minimizer of $E$) and $a^*$ a minimizer of $E^-$ it is the interval $I$, and with $g$
the best assignment $b$ found by a search it is the estimate $I_1 = E(b) - E^-(a^*)$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE", Equation (6), and subsection "Greedy estimation of a
good approximation for I", Equation (8). -/
noncomputable def interval (g aStar : Assignment Rot) : ℝ :=
  S.energy g - S.lowerEnergy aStar

/-- **Changing one rotamer in a symmetric pair sum.** For a pairwise table `P` with
`P i r j s = P j s i r`, replacing the rotamer at position `i` of an assignment by `t` changes
$\sum_{k < l} P(k_{a_k}, l_{a_l})$ by $\sum_{j \ne i} (P(i_t, j_{a_j}) - P(i_{a_i}, j_{a_j}))$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, Supporting
Information, Text S1 (proof of Proposition 1). -/
private theorem pairSum_update (P : ∀ i, Rot i → ∀ j, Rot j → ℝ)
    (hP : ∀ i r j s, P i r j s = P j s i r) (a : Assignment Rot) (i : Fin n) (t : Rot i) :
    ∑ k, ∑ l ∈ Ioi k, P k (update a i t k) l (update a i t l) -
        ∑ k, ∑ l ∈ Ioi k, P k (a k) l (a l) =
      ∑ j ∈ univ.erase i, (P i t j (a j) - P i (a i) j (a j)) := by
  set G : Fin n → Fin n → ℝ := fun k l =>
    P k (update a i t k) l (update a i t l) - P k (a k) l (a l) with hG
  have h0 : ∀ k l, k ≠ i → l ≠ i → G k l = 0 := by
    intro k l hk hl
    simp only [hG]
    rw [update_of_ne hk, update_of_ne hl, sub_self]
  have hrow : ∀ k, ∑ l ∈ Ioi k, G k l =
      (if k = i then ∑ l ∈ Ioi i, G i l else 0) + (if k < i then G k i else 0) := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp
    · rw [ite_eq_right hk, zero_add]
      rw [Finset.sum_congr rfl (g := fun l => if l = i then G k i else 0)]
      · rw [Finset.sum_ite_eq']
        simp [mem_Ioi]
      · intro l _
        by_cases hl : l = i
        · subst hl
          simp
        · rw [ite_eq_right hl]
          exact h0 k l hk hl
  have hsym : ∀ k, G k i = G i k := by
    intro k
    simp only [hG]
    rw [hP k, hP k (a k)]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  change ∑ k, ∑ l ∈ Ioi k, G k l = _
  rw [Finset.sum_congr rfl (fun k _ => hrow k), Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (mem_univ i)]
  rw [← Finset.sum_filter]
  simp_rw [hsym]
  have hsplit : univ.erase i = Ioi i ∪ univ.filter (· < i) := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_filter, true_and]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
  rw [hsplit, Finset.sum_union]
  · have hval : ∀ j, j ≠ i → G i j = P i t j (a j) - P i (a i) j (a j) := by
      intro j hj
      simp only [hG]
      rw [update_self, update_of_ne hj]
    apply congrArg₂ <;> apply Finset.sum_congr rfl <;> intro j hj
    · exact hval j (ne_of_gt (mem_Ioi.mp hj))
    · exact hval j (ne_of_lt (mem_filter.mp hj).2)
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [mem_Ioi, mem_filter, mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2

/-- **Changing one rotamer changes only the terms at its position.** For every assignment $a$,
position $i$ and rotamer $t$ at $i$, let $a'$ be $a$ with $a_i$ replaced by $t$. Then
$E^-(a') - E^-(a) = \bigl[E^-(i_t) + \sum_{j \ne i} E^-(i_t, j_{a_j})\bigr] -
\bigl[E^-(i_{a_i}) + \sum_{j \ne i} E^-(i_{a_i}, j_{a_j})\bigr]$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, Supporting
Information, Text S1 (proof of Proposition 1). -/
theorem lowerEnergy_update_sub (a : Assignment Rot) (i : Fin n) (t : Rot i) :
    S.lowerEnergy (update a i t) - S.lowerEnergy a =
      (S.selfLower i t + ∑ j ∈ univ.erase i, S.pairLower i t j (a j)) -
        (S.selfLower i (a i) + ∑ j ∈ univ.erase i, S.pairLower i (a i) j (a j)) := by
  have hpair := pairSum_update S.pairLower S.pairLower_comm a i t
  have hself : ∑ k, S.selfLower k (update a i t k) =
      S.selfLower i t + ∑ k ∈ univ.erase i, S.selfLower k (a k) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
  have hself' : ∑ k, S.selfLower k (a k) =
      S.selfLower i (a i) + ∑ k ∈ univ.erase i, S.selfLower k (a k) :=
    (Finset.add_sum_erase _ _ (mem_univ i)).symm
  rw [Finset.sum_sub_distrib] at hpair
  unfold lowerEnergy
  linarith

section Criterion

variable [∀ i, Fintype (Rot i)] [∀ i, Nonempty (Rot i)]

/-- **The criterion lowers the bound by more than the interval.** With finitely many rotamers at
each position, at least one, let the assignment $a$ use rotamer $r$ at position $i$, and let the
iMinDEE criterion hold for $r$ and $t$ at $i$ with the real $I'$. Then replacing $r$ by $t$ in
$a$ gives an assignment $a'$ with $E^-(a') < E^-(a) - I'$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, Supporting
Information, Text S1 (proof of Proposition 1). -/
theorem lowerEnergy_update_lt {a : Assignment Rot} {i : Fin n} {r t : Rot i} {I' : ℝ}
    (hr : a i = r) (h : S.IMinDEECriterion i r t I') :
    S.lowerEnergy (update a i t) < S.lowerEnergy a - I' := by
  have hsub := S.lowerEnergy_update_sub a i t
  have hmax : ∑ j ∈ univ.erase i, S.pairLower i t j (a j) ≤
      ∑ j ∈ univ.erase i, univ.sup' univ_nonempty (S.pairLower i t j) :=
    Finset.sum_le_sum fun j _ => Finset.le_sup' (S.pairLower i t j) (mem_univ (a j))
  have hmin : ∑ j ∈ univ.erase i, univ.inf' univ_nonempty (S.pairLower i r j) ≤
      ∑ j ∈ univ.erase i, S.pairLower i r j (a j) :=
    Finset.sum_le_sum fun j _ => Finset.inf'_le (S.pairLower i r j) (mem_univ (a j))
  subst hr
  unfold IMinDEECriterion at h
  linarith

/-- **The criterion compares two different rotamers.** With finitely many rotamers at each
position, at least one, if the iMinDEE criterion holds for rotamers `r` and `t` at position `i`
with a real $I' \ge 0$, then `r ≠ t`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE", Equation (7). -/
theorem ne_of_iMinDEECriterion {i : Fin n} {r t : Rot i} {I' : ℝ} (hI' : 0 ≤ I')
    (h : S.IMinDEECriterion i r t I') : r ≠ t := by
  rintro rfl
  have : ∑ j ∈ univ.erase i, univ.inf' univ_nonempty (S.pairLower i r j) ≤
      ∑ j ∈ univ.erase i, univ.sup' univ_nonempty (S.pairLower i r j) :=
    Finset.sum_le_sum fun j _ => (Finset.inf'_le _ (mem_univ (Classical.arbitrary _))).trans
      (Finset.le_sup' _ (mem_univ _))
  unfold IMinDEECriterion at h
  linarith

/-- **iMinDEE criterion (Proposition 1).** With finitely many rotamers at each position, at least
one, let $a^*$ minimize $E^-$ over all rotamer assignments, and let $g$ be an assignment with
$E(g) - E^-(a^*) \le I'$, as is every minGMEC (minimizer of $E$) whenever $I \le I'$. If the
iMinDEE criterion holds for rotamers $r$ and $t$ at position $i$ with this $I'$, then $g$ does
not use $r$ at position $i$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE", Equation (7) and Proposition 1, and Supporting
Information, Text S1. -/
theorem apply_ne_of_iMinDEECriterion {g aStar : Assignment Rot} {i : Fin n} {r t : Rot i}
    {I' : ℝ} (ha : IsMinOn S.lowerEnergy Set.univ aStar) (hI : S.interval g aStar ≤ I')
    (h : S.IMinDEECriterion i r t I') : g i ≠ r := by
  intro hgi
  have hlt := S.lowerEnergy_update_lt hgi h
  have h1 := S.lowerEnergy_le_energy g
  have h2 := isMinOn_univ_iff.mp ha (update g i t)
  unfold interval at hI
  linarith

/-- **Pruning keeps every assignment within the interval.** With finitely many rotamers at each
position, at least one, let $a^*$ minimize $E^-$ over all rotamer assignments, and let $g$ be an
assignment with $E(g) - E^-(a^*) \le I'$, as is every minGMEC whenever $I \le I'$. Then $g$
survives iMinDEE pruning at $I'$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE", Proposition 1. -/
theorem mem_survivors {g aStar : Assignment Rot} {I' : ℝ}
    (ha : IsMinOn S.lowerEnergy Set.univ aStar) (hI : S.interval g aStar ≤ I') :
    g ∈ S.survivors I' := by
  rintro i ⟨t, -, h⟩
  exact S.apply_ne_of_iMinDEECriterion ha hI h rfl

end Criterion

/-- **The interval is nonnegative.** If $a^*$ minimizes $E^-$ over all rotamer assignments, then
$E(g) - E^-(a^*) \ge 0$ for every assignment $g$, so in particular $I \ge 0$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE", Equation (6). -/
theorem interval_nonneg {g aStar : Assignment Rot} (ha : IsMinOn S.lowerEnergy Set.univ aStar) :
    0 ≤ S.interval g aStar := by
  have h1 := S.lowerEnergy_le_energy g
  have h2 := isMinOn_univ_iff.mp ha g
  unfold interval
  linarith

/-- **The greedy estimate bounds the interval.** If $g$ minimizes $E$ over all rotamer assignments,
then $E(g) - E^-(a^*) \le E(b) - E^-(a^*)$ for all assignments $b$ and $a^*$: the estimate
$I_1$ computed from any assignment $b$ is at least $I$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Greedy estimation of a good approximation for I", Equation (8) and
Proposition 2. -/
theorem interval_le_interval {g : Assignment Rot} (hg : IsMinOn S.energy Set.univ g)
    (b aStar : Assignment Rot) : S.interval g aStar ≤ S.interval b aStar := by
  have := isMinOn_univ_iff.mp hg b
  unfold interval
  linarith

/-- **A minGMEC exists.** With finitely many rotamers at each position, at least one, some
rotamer assignment minimizes the minimized energy $E$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE". -/
theorem exists_isMinOn_energy [∀ i, Finite (Rot i)] [∀ i, Nonempty (Rot i)] :
    ∃ g, IsMinOn S.energy Set.univ g := by
  obtain ⟨g, -, hg⟩ := Set.exists_min_image Set.univ S.energy Set.finite_univ Set.univ_nonempty
  exact ⟨g, isMinOn_iff.mpr hg⟩

/-- **An assignment of lowest energy bound exists.** With finitely many rotamers at each position,
at least one, some rotamer assignment minimizes the lower energy bound $E^-$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE". -/
theorem exists_isMinOn_lowerEnergy [∀ i, Finite (Rot i)] [∀ i, Nonempty (Rot i)] :
    ∃ aStar, IsMinOn S.lowerEnergy Set.univ aStar := by
  obtain ⟨a, -, ha⟩ :=
    Set.exists_min_image Set.univ S.lowerEnergy Set.finite_univ Set.univ_nonempty
  exact ⟨a, isMinOn_iff.mpr ha⟩

section GEM

variable [∀ i, Fintype (Rot i)] [∀ i, Nonempty (Rot i)]

/-- **A best surviving assignment exists.** With finitely many rotamers at each position, at least
one, if some assignment survives iMinDEE pruning at the real $I'$, then some surviving assignment
minimizes $E$ over all surviving assignments.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Greedy estimation of a good approximation for I". -/
theorem exists_isMinOn_survivors {I' : ℝ} (h : (S.survivors I').Nonempty) :
    ∃ b ∈ S.survivors I', IsMinOn S.energy (S.survivors I') b := by
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image _ S.energy (Set.toFinite _) h
  exact ⟨b, hb, isMinOn_iff.mpr hmin⟩

/-- **Greedy estimation of minimization: the stopping test (Proposition 2).** With finitely many
rotamers at each position, at least one, let $g$ minimize $E$ and $a^*$ minimize $E^-$ over all
rotamer assignments, let $I_0$ be any real (a guess for $I$), and let $b$ minimize $E$ over the
assignments that survive iMinDEE pruning at $I_0$. If $I_1 = E(b) - E^-(a^*) \le I_0$, then
$I \le I_0$, $g$ survives pruning at $I_0$, and $b$ minimizes $E$ over all assignments.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Greedy estimation of a good approximation for I", Equation (8) and
Proposition 2. -/
theorem gem_stop {g aStar b : Assignment Rot} {I₀ : ℝ} (hg : IsMinOn S.energy Set.univ g)
    (ha : IsMinOn S.lowerEnergy Set.univ aStar) (hb : IsMinOn S.energy (S.survivors I₀) b)
    (h : S.interval b aStar ≤ I₀) :
    S.interval g aStar ≤ I₀ ∧ g ∈ S.survivors I₀ ∧ IsMinOn S.energy Set.univ b := by
  have hI : S.interval g aStar ≤ I₀ := (S.interval_le_interval hg b aStar).trans h
  have hgs := S.mem_survivors ha hI
  refine ⟨hI, hgs, isMinOn_univ_iff.mpr fun a => ?_⟩
  exact (isMinOn_iff.mp hb g hgs).trans (isMinOn_univ_iff.mp hg a)

/-- **Greedy estimation of minimization: the second search (Proposition 2).** With finitely many
rotamers at each position, at least one, let $g$ minimize $E$ and $a^*$ minimize $E^-$ over all
rotamer assignments, and let $b$ be any assignment, such as the best one found by a first search,
with $I_1 = E(b) - E^-(a^*)$. Then $I \le I_1$, some assignment surviving iMinDEE pruning at
$I_1$ minimizes $E$ over the surviving assignments, and every such assignment minimizes $E$ over
all assignments.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Greedy estimation of a good approximation for I", Equation (8) and
Proposition 2. -/
theorem gem_second_search {g aStar : Assignment Rot} (hg : IsMinOn S.energy Set.univ g)
    (ha : IsMinOn S.lowerEnergy Set.univ aStar) (b : Assignment Rot) :
    S.interval g aStar ≤ S.interval b aStar ∧
      (∃ b' ∈ S.survivors (S.interval b aStar),
        IsMinOn S.energy (S.survivors (S.interval b aStar)) b') ∧
      ∀ b', IsMinOn S.energy (S.survivors (S.interval b aStar)) b' →
        IsMinOn S.energy Set.univ b' := by
  have hI := S.interval_le_interval hg b aStar
  have hgs := S.mem_survivors ha hI
  refine ⟨hI, S.exists_isMinOn_survivors ⟨g, hgs⟩, fun b' hb' => ?_⟩
  exact isMinOn_univ_iff.mpr fun a =>
    (isMinOn_iff.mp hb' g hgs).trans (isMinOn_univ_iff.mp hg a)

/-- **A\* search over the surviving assignments.** With finitely many rotamers at each position,
at least one, the list `l` enumerates exactly the assignments surviving iMinDEE pruning at the
real $I'$, in nondecreasing order of $E^-$; the search minimizes its first `k` entries, and `b`
is one of them of least minimized energy $E$; and either `k` is the length of `l` or the lower
bound $E^-$ of the next entry is at least $E(b)$, where the search stops.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsections "MinDEE/A*" and "Greedy estimation of a good approximation for I". -/
structure IsAStarSearch (I' : ℝ) (l : List (Assignment Rot)) (k : ℕ) (b : Assignment Rot) :
    Prop where
  /-- The list holds exactly the surviving assignments. -/
  mem_iff : ∀ a, a ∈ l ↔ a ∈ S.survivors I'
  /-- The list is in nondecreasing order of the lower energy bound. -/
  pairwise_le : l.Pairwise fun a c => S.lowerEnergy a ≤ S.lowerEnergy c
  /-- The returned assignment is among the first `k` entries. -/
  mem_take : b ∈ l.take k
  /-- The returned assignment has the least minimized energy among the first `k` entries. -/
  energy_le : ∀ c ∈ l.take k, S.energy b ≤ S.energy c
  /-- The search stops at the end of the list or before an entry whose lower bound is at least
  the best minimized energy found. -/
  stop : ∀ h : k < l.length, S.energy b ≤ S.lowerEnergy l[k]

/-- **A\* search finds a best surviving assignment.** With finitely many rotamers at each
position, at least one, the assignment `b` returned by an A\* search over the assignments
surviving iMinDEE pruning at $I'$ survives that pruning and minimizes $E$ over all surviving
assignments.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE/A*". -/
theorem IsAStarSearch.isMinOn {I' : ℝ} {l : List (Assignment Rot)} {k : ℕ} {b : Assignment Rot}
    (h : S.IsAStarSearch I' l k b) :
    b ∈ S.survivors I' ∧ IsMinOn S.energy (S.survivors I') b := by
  refine ⟨(h.mem_iff b).mp (List.mem_of_mem_take h.mem_take), isMinOn_iff.mpr fun c hc => ?_⟩
  have hcl := (h.mem_iff c).mpr hc
  rw [← List.take_append_drop k l, List.mem_append] at hcl
  rcases hcl with hc1 | hc2
  · exact h.energy_le c hc1
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc2
    rw [List.getElem_drop]
    rw [List.length_drop] at hm
    have hk : k < l.length := by omega
    have hkm : k + m < l.length := by omega
    have hle : S.lowerEnergy l[k] ≤ S.lowerEnergy l[k + m] := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        exact le_rfl
      · exact List.pairwise_iff_getElem.mp h.pairwise_le k (k + m) hk hkm (by omega)
    exact (h.stop hk).trans (hle.trans (S.lowerEnergy_le_energy _))

/-- **An A\* search exists.** With finitely many rotamers at each position, at least one, if some
assignment survives iMinDEE pruning at the real $I'$, then there is an A\* search over the
surviving assignments: a list of all of them in nondecreasing order of $E^-$, a number of entries
minimized and an assignment returned.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE/A*". -/
theorem exists_isAStarSearch {I' : ℝ} (h : (S.survivors I').Nonempty) :
    ∃ l k b, S.IsAStarSearch I' l k b := by
  classical
  obtain ⟨b, hb, hmin⟩ := S.exists_isMinOn_survivors h
  let l := (univ.filter (· ∈ S.survivors I')).toList.mergeSort
    fun a c => decide (S.lowerEnergy a ≤ S.lowerEnergy c)
  have hmem : ∀ a, a ∈ l ↔ a ∈ S.survivors I' := by
    intro a
    simp [l, List.mem_mergeSort]
  refine ⟨l, l.length, b, ⟨hmem, ?_, ?_, ?_, ?_⟩⟩
  · have := List.pairwise_mergeSort (l := (univ.filter (· ∈ S.survivors I')).toList)
      (le := fun a c => decide (S.lowerEnergy a ≤ S.lowerEnergy c))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at *
        exact hab.trans hbc)
      (fun a c => by simpa using le_total _ _)
    exact this.imp fun h => by simpa using h
  · rw [List.take_length]
    exact (hmem b).mpr hb
  · intro c hc
    rw [List.take_length] at hc
    exact isMinOn_iff.mp hmin c ((hmem c).mp hc)
  · intro hk
    exact absurd hk (lt_irrefl _)

end GEM

/-- **Rigid internal energy.** $E(i_r)$, the internal energy of rotamer `r` at position `i` at its
modal conformation.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Rigid DEE criterion". -/
def rigidSelf (i : Fin n) (r : Rot i) : ℝ :=
  S.internalEnergy i r (S.modal i r)

/-- **Rigid pairwise energy.** $E(i_r, j_s)$, the pairwise energy of rotamer `r` at position `i`
and rotamer `s` at position `j` at their modal conformations.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Rigid DEE criterion". -/
def rigidPair (i : Fin n) (r : Rot i) (j : Fin n) (s : Rot j) : ℝ :=
  S.pairEnergy i r j s (S.modal i r) (S.modal j s)

/-- **Rigid energy of an assignment.**
$E(a) = E_t + \sum_i E(i_{a_i}) + \sum_{i < j} E(i_{a_i}, j_{a_j})$ with the rigid internal and
pairwise energies at the modal conformations.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Rigid DEE criterion", Equation (1). -/
def rigidEnergy (a : Assignment Rot) : ℝ :=
  S.templateEnergy + ∑ i, S.rigidSelf i (a i) + ∑ i, ∑ j ∈ Ioi i, S.rigidPair i (a i) j (a j)

section Rigid

variable {S}

/-- **Point voxels: the internal-energy bounds are the rigid energies.** If every voxel is the
single point of its modal conformation, then $E^-(i_r) = E(i_r)$ for every rotamer.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsections "Rigid DEE criterion" and "MinDEE". -/
theorem selfLower_eq_rigidSelf (hpt : ∀ i r, S.voxel i r = {S.modal i r}) :
    S.selfLower = S.rigidSelf := by
  funext i r
  simp [selfLower, rigidSelf, hpt]

/-- **Point voxels: the pairwise-energy bounds are the rigid energies.** If every voxel is the
single point of its modal conformation, then $E^-(i_r, j_s) = E(i_r, j_s)$ for every pair of
rotamers.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsections "Rigid DEE criterion" and "MinDEE". -/
theorem pairLower_eq_rigidPair (hpt : ∀ i r, S.voxel i r = {S.modal i r}) :
    S.pairLower = S.rigidPair := by
  funext i r j s
  simp [pairLower, rigidPair, hpt]

/-- **Point voxels: one conformation per assignment.** If every voxel is the single point of its
modal conformation, then the only conformation of an assignment `a` puts every position `i` at
the modal conformation of `a i`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem conformations_eq_singleton (hpt : ∀ i r, S.voxel i r = {S.modal i r})
    (a : Assignment Rot) : S.conformations a = {fun i => S.modal i (a i)} := by
  ext χ
  simp [conformations, hpt, funext_iff]

/-- **Point voxels: the minimized energy is the rigid energy.** If every voxel is the single point
of its modal conformation, then $E(a)$ is the rigid energy of every assignment `a`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem energy_eq_rigidEnergy (hpt : ∀ i r, S.voxel i r = {S.modal i r}) :
    S.energy = S.rigidEnergy := by
  funext a
  rw [energy, conformations_eq_singleton hpt, Set.image_singleton, csInf_singleton]
  rfl

/-- **Point voxels: the lower energy bound is the rigid energy.** If every voxel is the single
point of its modal conformation, then $E^-(a)$ is the rigid energy of every assignment `a`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE", Equation (4). -/
theorem lowerEnergy_eq_rigidEnergy (hpt : ∀ i r, S.voxel i r = {S.modal i r}) :
    S.lowerEnergy = S.rigidEnergy := by
  funext a
  simp only [lowerEnergy, rigidEnergy, selfLower_eq_rigidSelf hpt, pairLower_eq_rigidPair hpt]

/-- **Point voxels: the lower bound is exact.** If every voxel is the single point of its modal
conformation, then $E^-(a) = E(a)$ for every assignment `a`.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "MinDEE". -/
theorem lowerEnergy_eq_energy (hpt : ∀ i r, S.voxel i r = {S.modal i r}) :
    S.lowerEnergy = S.energy := by
  rw [lowerEnergy_eq_rigidEnergy hpt, energy_eq_rigidEnergy hpt]

/-- **Point voxels: the interval is zero.** If every voxel is the single point of its modal
conformation, $g$ minimizes $E$ and $a^*$ minimizes $E^-$ over all rotamer assignments, then
$I = E(g) - E^-(a^*) = 0$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Interval MinDEE", Equation (6). -/
theorem interval_eq_zero (hpt : ∀ i r, S.voxel i r = {S.modal i r}) {g aStar : Assignment Rot}
    (hg : IsMinOn S.energy Set.univ g) (ha : IsMinOn S.lowerEnergy Set.univ aStar) :
    S.interval g aStar = 0 := by
  have h1 := isMinOn_univ_iff.mp hg aStar
  have h2 := isMinOn_univ_iff.mp ha g
  rw [lowerEnergy_eq_energy hpt] at h2
  unfold interval
  rw [lowerEnergy_eq_energy hpt]
  linarith

variable [∀ i, Fintype (Rot i)] [∀ i, Nonempty (Rot i)]

/-- **Point voxels: iMinDEE is the Desmet condition.** With finitely many rotamers at each
position, at least one, if every voxel is the single point of its modal conformation, $g$
minimizes $E$ and $a^*$ minimizes $E^-$ over all rotamer assignments, then the iMinDEE criterion
for rotamers $r$ and $t$ at position $i$ with $I' = I = E(g) - E^-(a^*)$ holds exactly when the
Desmet condition holds for them on the rigid internal and pairwise energies.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Rigid DEE criterion", Equation (2), and subsection "Interval MinDEE",
Equation (7). -/
theorem iMinDEECriterion_interval_iff (hpt : ∀ i r, S.voxel i r = {S.modal i r})
    {g aStar : Assignment Rot} (hg : IsMinOn S.energy Set.univ g)
    (ha : IsMinOn S.lowerEnergy Set.univ aStar) {i : Fin n} {r t : Rot i} :
    S.IMinDEECriterion i r t (S.interval g aStar) ↔
      desmetCriterion S.rigidSelf S.rigidPair i r t := by
  rw [interval_eq_zero hpt hg ha, IMinDEECriterion, desmetCriterion, sub_zero,
    selfLower_eq_rigidSelf hpt, pairLower_eq_rigidPair hpt]

/-- **Rigid dead-end elimination.** With finitely many rotamers at each position, at least one, if
every voxel is the single point of its modal conformation and $g$ minimizes the rigid energy over
all rotamer assignments (a global minimum energy conformation), and the Desmet condition holds for
rotamers $r$ and $t$ at position $i$ on the rigid internal and pairwise energies, then $g$ does
not use $r$ at position $i$.

Source: P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers",
PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section
"Results", subsection "Rigid DEE criterion", Equation (2). -/
theorem apply_ne_of_desmetCriterion (hpt : ∀ i r, S.voxel i r = {S.modal i r})
    {g : Assignment Rot} (hg : IsMinOn S.rigidEnergy Set.univ g) {i : Fin n} {r t : Rot i}
    (h : desmetCriterion S.rigidSelf S.rigidPair i r t) : g i ≠ r := by
  rw [← energy_eq_rigidEnergy hpt] at hg
  obtain ⟨aStar, ha⟩ := S.exists_isMinOn_lowerEnergy
  exact S.apply_ne_of_iMinDEECriterion ha le_rfl
    ((iMinDEECriterion_interval_iff hpt hg ha).mpr h)

end Rigid

end ContinuousRotamerSystem

end Domains.Biology.ComputationalBiology.IntervalMinDEE
