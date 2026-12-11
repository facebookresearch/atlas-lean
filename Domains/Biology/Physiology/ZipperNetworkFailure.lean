/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A zipper network for an elastin-rich extracellular matrix

We index the honeycomb strip by zigzag rows. The longitudinal springs in the eight inner rows
form alternating left- and right-anchored fibers; transverse springs are proteoglycans. This is a
coordinate realization of the topology, not a reconstruction of measured joint coordinates.
Rest positions, fiber tips, annealing proposals, draws and stopping tolerance are inputs. The
paper does not publish individual realizations or an annealing schedule. Local force balance is a
consequence for an *exact* differentiable minimum, not an assertion about the annealer's output.

## Reference

* M. C. Ritter, R. Jesudason, A. Majumdar, D. Stamenović, J. A. Buczek-Thomas, P. J. Stone,
  M. A. Nugent and B. Suki, *A zipper network model of the failure mechanics of extracellular
  matrices*, PNAS 106 (2009), 1081–1086, https://doi.org/10.1073/pnas.0808414106.
-/

@[expose] public section

namespace ZipperNetwork

open scoped Topology
open Filter

/-- A pin joint is specified by a zigzag row (0–9) and a column (0–20).
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”; Fig. 1. -/
abbrev Site := Fin 10 × Fin 21

/-- A configuration assigns each joint a point of the Euclidean plane.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
abbrev Position := Site → EuclideanSpace ℝ (Fin 2)

/-- The 286 axial springs: twenty row bonds per row; ten odd-column links in each of five
inter-row gaps, and nine even-column links in each of the four intervening gaps.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”; Fig. 1. -/
inductive Bond where
  | row (i : Fin 10) (j : Fin 20)
  | oddLink (i : Fin 5) (j : Fin 10)
  | evenLink (i : Fin 4) (j : Fin 9)
  deriving DecidableEq, Fintype

/-- Counting longitudinal and transverse axial springs gives 200 + 50 + 36 = 286.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
theorem card_bond : Fintype.card Bond = 286 := by
  rw [← Fintype.card_congr Bond.proxyTypeEquiv]
  simp [Bond.proxyType]

/-- Row bonds join consecutive columns. Between rows `2i` and `2i+1` the links are at columns
`2j+1`; between `2i+1` and `2i+2` they are at columns `2j+2`. Thus neighboring hexagons share
joints rather than having independent endpoint coordinates.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”; Fig. 1. -/
def Bond.ends : Bond → Site × Site
  | .row i j => ((i, j.castSucc), (i, j.succ))
  | .oddLink i j => ((⟨2 * i.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩),
      (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩))
  | .evenLink i j => ((⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val + 2, by omega⟩),
      (⟨2 * i.val + 2, by omega⟩, ⟨2 * j.val + 2, by omega⟩))

/-- Each inner row has a fiber of `11 + tips i` of its 20 bonds. Value 4 represents a
three-quarter span; the two open ends cannot meet in a row. Tips are input data, not inferred
from a simulated failure curve. The paper gives only an approximate reach.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “ZNM”; Fig. 1. -/
abbrev Tips := Fin 8 → Fin 9

/-- In inner rows 1, 3, 5, 7 elastin occupies the first `11 + tip` bonds; in rows 2, 4, 6, 8 it
occupies the last `11 + tip`. Every remaining row bond and every transverse bond is proteoglycan.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “ZNM”; Fig. 1. -/
def Bond.isElastin (tips : Tips) : Bond → Bool
  | .row i j => if h : 0 < i.val ∧ i.val < 9 then
      let span := 11 + (tips ⟨i.val - 1, by omega⟩).val
      if i.val % 2 = 1 then decide (j.val < span) else decide (20 ≤ j.val + span)
    else false
  | _ => false

/-- No path of elastin springs connects a left boundary joint to a right boundary joint,
for any admissible fiber tips. A path may traverse a spring in either direction.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “ZNM”; Fig. 1. -/
theorem elastin_does_not_percolate (tips : Tips) (i j : Fin 10) :
    ¬ Relation.ReflTransGen (fun u v : Site => ∃ e : Bond, e.isElastin tips = true ∧
      (e.ends = (u, v) ∨ e.ends = (v, u))) (i, 0) (j, 20) := by
  let leftSide (v : Site) : Prop := if v.1.val % 2 = 1 then v.2.val < 20 else v.2.val = 0
  have invariant (e : Bond) (he : e.isElastin tips = true) :
      leftSide e.ends.1 ↔ leftSide e.ends.2 := by
    cases e with
    | row a b =>
      by_cases h : 0 < a.val ∧ a.val < 9
      · have ht := (tips ⟨a.val - 1, by omega⟩).isLt
        by_cases ho : a.val % 2 = 1 <;>
          simp [Bond.isElastin, h, ho, leftSide, Bond.ends] at he ⊢ <;> omega
      · simp only [Bond.isElastin, dif_neg h, Bool.false_eq_true] at he
    | oddLink a b => simp [Bond.isElastin] at he
    | evenLink a b => simp [Bond.isElastin] at he
  intro path
  have preserve {v : Site} (p : Relation.ReflTransGen (fun u v : Site => ∃ e : Bond,
      e.isElastin tips = true ∧ (e.ends = (u, v) ∨ e.ends = (v, u))) (i, 0) v) : leftSide v := by
    induction p with
    | refl => simp [leftSide]
    | tail _ step ih =>
      obtain ⟨e, he, h | h⟩ := step
      · exact (h ▸ invariant e he).mp ih
      · exact (h ▸ invariant e he).mpr ih
  have := preserve path
  simp [leftSide] at this

/-- Each spring has stiffness 6 for elastin and 2 for proteoglycan (arbitrary units).
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “ZNM”. -/
def Bond.stiffness (tips : Tips) (e : Bond) : ℝ := if e.isElastin tips then 6 else 2

/-- Local engineering-strain failure limits are 2 for elastin and 1/200 for proteoglycan.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “ZNM”. -/
noncomputable def Bond.threshold (tips : Tips) (e : Bond) : ℝ :=
  if e.isElastin tips then 2 else 1 / 200

/-- A row-major numbering of the 200 row bonds, 50 odd links and 36 even links. This
numbering chooses one orientation of each distinct hinge; it has no mechanical significance.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Fig. 1; indexing convention. -/
def Bond.index : Bond → ℕ
  | .row i j => 20 * i.val + j.val
  | .oddLink i j => 200 + 10 * i.val + j.val
  | .evenLink i j => 250 + 9 * i.val + j.val

/-- For incident bonds with a unique shared endpoint, the ordered triple of outer, shared and
outer joints. Disjoint bonds give `none`; repeating a bond uses its first endpoint as center.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
def hinge (e f : Bond) : Option (Site × Site × Site) :=
  let (a, b) := e.ends
  let (c, d) := f.ends
  if a = c then some (b, a, d) else if a = d then some (b, a, c)
  else if b = c then some (a, b, d) else if b = d then some (a, b, c) else none

/-- Elastic modes are axial bonds or pairs of bonds meeting at a pin joint. Only the modes
returned by `modes` are summed.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
abbrev Mode := Bond ⊕ (Bond × Bond)

/-- For a finite intact set `s`, include each intact axial spring and one bend for each pair of
intact springs incident to the same joint, in increasing bond-index order. A missing spring
therefore contributes neither stretch nor bending energy.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
def modes (s : Finset Bond) : Finset Mode :=
  s.disjSum ((s ×ˢ s).filter fun ef => ef.1.index < ef.2.index ∧ (hinge ef.1 ef.2).isSome)

/-- An axial mode measures Euclidean length, a hinge measures the angle between its two arms at
the shared vertex (the value for a nonincident pair, never summed, is zero).
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
noncomputable def measure (p : Position) : Mode → ℝ
  | .inl e => dist (p e.ends.1) (p e.ends.2)
  | .inr (e, f) => match hinge e f with
    | some (a, b, c) => EuclideanGeometry.angle (p a) (p b) (p c)
    | none => 0

/-- Coefficient of a mode: its material's axial spring constant, or the angular constant 0.1.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “ZNM”. -/
noncomputable def coefficient (tips : Tips) : Mode → ℝ
  | .inl e => e.stiffness tips
  | .inr _ => 1 / 10

/-- For rest configuration `r`, positions `p`, material tips and intact set `s`, the elastic
energy is the sum of `c (m(p) − m(r))² / 2` over all intact length and joint-angle modes.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
noncomputable def energy (tips : Tips) (r : Position) (s : Finset Bond) (p : Position) : ℝ :=
  ∑ a ∈ modes s, coefficient tips a * (measure p a - measure r a) ^ 2 / 2

/-- The stress-free configuration stores no energy for any intact set or fiber tips.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”;
derived here. -/
theorem energy_rest (tips : Tips) (r : Position) (s : Finset Bond) : energy tips r s r = 0 := by
  simp [energy]

/-- If along a configuration path each intact mode has derivative `v a` at `x`, the total energy
has derivative `∑ c Δm v` there. The free-coordinate forces include both length and angle terms;
for paths parametrized by imposed strain this derivative is the model stress on a smooth branch.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”;
derived here. -/
theorem energy_hasDerivAt (tips : Tips) (r : Position) (s : Finset Bond) (p : ℝ → Position)
    (x : ℝ) (v : Mode → ℝ) (hv : ∀ a ∈ modes s, HasDerivAt (fun t => measure (p t) a) (v a) x) :
    HasDerivAt (fun t => energy tips r s (p t))
      (∑ a ∈ modes s, coefficient tips a * (measure (p x) a - measure r a) * v a) x := by
  apply HasDerivAt.fun_sum
  intro a ha
  have h := ((((hv a ha).sub_const (measure r a)).fun_pow 2).const_mul
    (coefficient tips a)).div_const 2
  exact h.congr_deriv (by ring)

/-- If energy has a local minimum along a free virtual displacement and all surviving length
and bending modes have derivatives `v a` there, their weighted virtual work sums to zero.
No such exact minimum is assumed for a numerical annealing output.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”;
derived here. -/
theorem force_balance (tips : Tips) (r : Position) (s : Finset Bond) (p : ℝ → Position)
    (v : Mode → ℝ) (hmin : IsLocalMin (fun t => energy tips r s (p t)) 0)
    (hv : ∀ a ∈ modes s, HasDerivAt (fun t => measure (p t) a) (v a) 0) :
    ∑ a ∈ modes s, coefficient tips a * (measure (p 0) a - measure r a) * v a = 0 :=
  hmin.hasDerivAt_eq_zero (energy_hasDerivAt tips r s p 0 v hv)

/-- Remove from `s` all bonds whose extension divided by stress-free length exceeds the material
threshold. Equality survives. For a degenerate zero rest length Lean's quotient is zero; the
failure-test model below requires an injective rest embedding, excluding that case.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Testing the ZNM”. -/
noncomputable def survivors (tips : Tips) (r p : Position) (s : Finset Bond) : Finset Bond :=
  s.filter fun e => (measure p (.inl e) - measure r (.inl e)) / measure r (.inl e) ≤
    e.threshold tips

/-- With positive rest length a bond survives exactly when it was intact and its current length
is at most `(1 + threshold) × rest length`. In particular compression does not rupture a bond.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Testing the ZNM”;
derived here. -/
theorem mem_survivors_iff (tips : Tips) (r p : Position) (s : Finset Bond) (e : Bond)
    (hr : 0 < measure r (.inl e)) : e ∈ survivors tips r p s ↔
    e ∈ s ∧ measure p (.inl e) ≤ (1 + e.threshold tips) * measure r (.inl e) := by
  simp only [survivors, Finset.mem_filter, div_le_iff₀ hr]
  constructor <;> rintro ⟨he, h⟩ <;> refine ⟨he, ?_⟩ <;> linarith [h]

/-- At imposed strain `ε` and gauge width `w`, restore all left grip nodes to their reference
positions and translate the right grip by `ε w` horizontally. All other nodes, including the
ungripped top and bottom rows, keep the supplied positions.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
noncomputable def clamp (r p : Position) (w ε : ℝ) : Position := fun v =>
  if v.2 = 0 then r v else if v.2 = 20 then r v + EuclideanSpace.single 0 (ε * w) else p v

/-- One numerical trial supplies a free pin, a proposed position, a positive temperature and a
realization `0 ≤ u < 1` of the uniform acceptance draw. The proposal and schedule are inputs.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
structure Trial where
  pin : {v : Site // v.2 ≠ 0 ∧ v.2 ≠ 20}
  proposal : EuclideanSpace ℝ (Fin 2)
  temperature : {t : ℝ // 0 < t}
  draw : {u : ℝ // 0 ≤ u ∧ u < 1}

/-- For an energy change `d`, accept downhill moves; otherwise accept the proposed free-joint
move exactly when the supplied uniform draw is below `exp (−d/T)`, with positive temperature.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
noncomputable def annealTrial (tips : Tips) (r : Position) (s : Finset Bond)
    (p : Position) (a : Trial) : Position :=
  let q := Function.update p a.pin.val a.proposal
  let d := energy tips r s q - energy tips r s p
  if d < 0 ∨ a.draw.val < Real.exp (-d / a.temperature.val) then q else p

/-- A finite run from `p` to `q` follows the supplied trials until ten consecutive relative
energy changes are below a positive tolerance. We use the magnitude relative to the preceding
energy and count an unchanged zero-energy state as quiet; no global optimality is required.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”. -/
def Anneals (tips : Tips) (r : Position) (s : Finset Bond) (tol : ℝ) (p q : Position) : Prop :=
  ∃ (n : ℕ) (path : ℕ → Position) (trial : ℕ → Trial), 0 < tol ∧ path 0 = p ∧ path n = q ∧
    (∀ i < n, path (i + 1) = annealTrial tips r s (path i) (trial i)) ∧
    let quiet := fun i =>
      let old := energy tips r s (path i)
      let new := energy tips r s (path (i + 1))
      if old = 0 then new = 0 else |(new - old) / old| < tol
    let stopped := fun k => 10 ≤ k ∧ ∀ j : Fin 10, quiet (k - 10 + j.val)
    stopped n ∧ ∀ k < n, ¬ stopped k

/-- A fixed-strain avalanche alternates full annealing and simultaneous threshold removal. It
stops with no break; otherwise it restarts from the relaxed positions with the strictly smaller
intact set. The natural-number index counts rounds with at least one rupture.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Testing the ZNM”. -/
inductive Avalanche (tips : Tips) (r : Position) (tol : ℝ) :
    Finset Bond → Position → Finset Bond → Position → ℕ → Prop where
  | stop {s p q} (relax : Anneals tips r s tol p q) (stable : survivors tips r q s = s) :
      Avalanche tips r tol s p s q 0
  | step {s p q t z n} (relax : Anneals tips r s tol p q) (broken : survivors tips r q s ≠ s)
      (next : Avalanche tips r tol (survivors tips r q s) q t z n) :
      Avalanche tips r tol s p t z (n + 1)

/-- For any completed avalanche, the number of breaking rounds plus the final number of bonds
is at most the initial number, and the final configuration has no over-threshold intact bond.
This bounds cascades, not the number of annealing iterations or the global failure strain.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Testing the ZNM”;
derived here. -/
theorem Avalanche.bound_and_stability {tips : Tips} {r : Position} {tol : ℝ} {s t : Finset Bond}
    {p q : Position} {n : ℕ} (h : Avalanche tips r tol s p t q n) :
    n + t.card ≤ s.card ∧ survivors tips r q t = t := by
  induction h with
  | stop _ stable => exact ⟨by simp, stable⟩
  | @step s p q t z n _ broken _ ih =>
    have hsub : survivors tips r q s ⊆ s := Finset.filter_subset _ _
    have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne hsub broken)
    exact ⟨by omega, ih.2⟩

/-- **Zipper network model of extracellular-matrix failure.** A finite stretching history starts
with all 286 bonds and injective planar rest positions. At 5% strain increments the left grip
is fixed and the right grip translated by strain times the positive initial width `w`. The input
`δ ∈ [0, 1/4)` specifies what counts as approximately three quarters of the width for each
fiber's horizontal reach. The rest mesh is noncrossing, with abscissae
increasing along each row. At each step an avalanche anneals the sum of stretch and joint-bending
energies, removes bonds strictly above their material threshold, and repeats at the same strain
until stable. The stress samples `σ i j` are the two-point numerical derivatives between any two
distinct ordered observations; no particular differentiation stencil is prescribed.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”, “ZNM”,
“Testing the ZNM”; Fig. 1. -/
def IsFailureTest (tips : Tips) (r : Position) (w δ tol : ℝ) (steps : ℕ)
    (intact : ℕ → Finset Bond) (pos : ℕ → Position) (σ : ℕ → ℕ → ℝ) : Prop :=
  0 < w ∧ 0 ≤ δ ∧ δ < 1 / 4 ∧ 0 < tol ∧ Function.Injective r ∧
    (∀ i j : Fin 10, (r (j, 20)) 0 - (r (i, 0)) 0 = w) ∧
    (∀ i : Fin 10, StrictMono fun j : Fin 21 => r (i, j) 0) ∧
    (∀ e f : Bond, e ≠ f →
      segment ℝ (r e.ends.1) (r e.ends.2) ∩ segment ℝ (r f.ends.1) (r f.ends.2) ⊆
      {r e.ends.1, r e.ends.2} ∩ {r f.ends.1, r f.ends.2}) ∧
    (∀ i : Fin 8,
      let row : Fin 10 := ⟨i.val + 1, by omega⟩
      let span := 11 + (tips i).val
      let tip : Fin 21 := if row.val % 2 = 1 then ⟨span, by dsimp [span]; omega⟩
        else ⟨20 - span, by omega⟩
      let grip : Fin 21 := if row.val % 2 = 1 then 0 else 20
      |(|r (row, tip) 0 - r (row, grip) 0| / w) - 3 / 4| ≤ δ) ∧
    intact 0 = Finset.univ ∧ pos 0 = r ∧
    (∀ i < steps, ∃ n, Avalanche tips r tol (intact i)
      (clamp r (pos i) w (((i + 1 : ℕ) : ℝ) / 20)) (intact (i + 1)) (pos (i + 1)) n) ∧
    ∀ i j : ℕ, i < j → j ≤ steps → σ i j =
      (energy tips r (intact j) (pos j) - energy tips r (intact i) (pos i)) /
        (((j : ℝ) - i) / 20)

/-- On a fixed intact set, if each mode has strain derivative `v a` at `ε`, the secant stresses
of the resulting energy curve converge to the weighted virtual work as the second strain tends
to `ε` through distinct strains. No finite-difference stencil or differentiability across a
rupture is assumed.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Methods, “Network Model”;
derived here. -/
theorem stress_secant_limit (tips : Tips) (r : Position) (s : Finset Bond) (p : ℝ → Position)
    (ε : ℝ) (v : Mode → ℝ) (hv : ∀ a ∈ modes s, HasDerivAt (fun t => measure (p t) a) (v a) ε) :
    Filter.Tendsto (slope (fun t => energy tips r s (p t)) ε) (𝓝[≠] ε)
      (𝓝 (∑ a ∈ modes s, coefficient tips a * (measure (p ε) a - measure r a) * v a)) :=
  (energy_hasDerivAt tips r s p ε v hv).tendsto_slope

/-- For a twice differentiable strain path on an unchanged network, the local stiffness at 20%
strain is the sum of `c ((m′)² + Δm m″)` over intact modes. More precisely, suppose the mode
rates `v` are derivatives in a neighborhood of 1/5 and have derivatives `a` at 1/5. Secant
slopes of the stress (the strain derivative of energy) tend to that sum. No law of linear
stiffness loss across different damaged networks is asserted.
Sources: Ritter et al. (2009), doi:10.1073/pnas.0808414106, Results, Fig. 4; Methods,
“Mechanical Testing”; derivative formula
derived here. -/
theorem stiffness_at_twenty_percent (tips : Tips) (r : Position) (s : Finset Bond)
    (p : ℝ → Position) (v : ℝ → Mode → ℝ) (a : Mode → ℝ)
    (hv : ∀ᶠ x in 𝓝 (1 / 5 : ℝ), ∀ m ∈ modes s,
      HasDerivAt (fun t => measure (p t) m) (v x m) x)
    (ha : ∀ m ∈ modes s, HasDerivAt (fun t => v t m) (a m) (1 / 5 : ℝ)) :
    Filter.Tendsto (slope (deriv (fun t => energy tips r s (p t))) (1 / 5 : ℝ))
      (𝓝[≠] (1 / 5 : ℝ)) (𝓝 (∑ m ∈ modes s, coefficient tips m *
        (v (1 / 5) m ^ 2 + (measure (p (1 / 5)) m - measure r m) * a m))) := by
  have hd : HasDerivAt (fun x => ∑ m ∈ modes s,
      coefficient tips m * (measure (p x) m - measure r m) * v x m)
      (∑ m ∈ modes s, coefficient tips m *
        (v (1 / 5) m ^ 2 + (measure (p (1 / 5)) m - measure r m) * a m)) (1 / 5 : ℝ) := by
    apply HasDerivAt.fun_sum
    intro m hm
    have h := (((hv.self_of_nhds m hm).sub_const (measure r m)).const_mul
      (coefficient tips m)).fun_mul (ha m hm)
    exact h.congr_deriv (by ring)
  apply HasDerivAt.tendsto_slope
  apply hd.congr_of_eventuallyEq
  exact hv.mono fun x hx => (energy_hasDerivAt tips r s p x (v x) hx).deriv

end ZipperNetwork
