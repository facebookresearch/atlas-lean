/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EfficientDominationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# EFFICIENT DOMINATION (PERFECT CODE) belongs to NP

A certificate for an instance `(n, E)` has two parts. The first is a certificate of the sparse
GRAPH COLORING verifier for the instance `(n, E, n)`: every graph on `n` vertices is
`n`-colorable, so it passes exactly when `(n, E)` is well formed. The second is a list `D` of
pairs `(v, u)`, read "`u` dominates `v`". The check `domCheck E D` asks that

* both endpoints of every edge occur as the first entry of a pair of `D`;
* in every pair `(v, u)` of `D`, `u = v` or `u` and `v` are the endpoints of an edge;
* for every edge `e` and every pair `(v, u)` of `D` with `v` an endpoint of `e`, `u` is each
  endpoint of `e` that occurs as the second entry of a pair of `D`.

The dominating set is the set of vertices that occur as the second entry of a pair, together with
the vertices on no edge. Pairs are only compared with edges and searched, never compared with each
other, and the vertex count is only compared, so the certificate stays short when `n` is large and
most vertices are isolated.

* `domCheck_sound`, `domCheck_complete`: on a well-formed instance, a passing list gives an
  efficient dominating set, and an efficient dominating set gives a passing list of `2 |E|`
  pairs.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`).
* `efficientDomination_mem_NP`: EFFICIENT DOMINATION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EfficientDomination

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: pairs `(v, u)`, read "`u` dominates `v`". -/
private abbrev Certificate := List (ℕ × ℕ)

/-- The vertex `y` occurs as the second entry of a pair of `D`. -/
private def named (D : Certificate) (y : ℕ) : Bool :=
  D.any fun p => decide (p.2 = y)

/-- Both endpoints of the edge `e` occur as the first entry of a pair of `D`. -/
private def edgeCovered (D : Certificate) (e : ℕ × ℕ) : Bool :=
  D.any (fun p => decide (p.1 = e.1)) && D.any (fun p => decide (p.1 = e.2))

/-- In the pair `p = (v, u)`, `u = v` or `u` and `v` are the endpoints of an edge of `E`. -/
private def pairClose (E : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool :=
  decide (p.2 = p.1) || E.any fun e =>
    (decide (e.1 = p.1) && decide (e.2 = p.2)) || (decide (e.1 = p.2) && decide (e.2 = p.1))

/-- For the edge `e` and the pair `p = (v, u)` of `D` with `v` an endpoint of `e`, `u` is each
endpoint of `e` that `D` names. -/
private def pairUnique (D : Certificate) (e p : ℕ × ℕ) : Bool :=
  !(decide (p.1 = e.1) || decide (p.1 = e.2)) ||
    ((!named D e.1 || decide (p.2 = e.1)) && (!named D e.2 || decide (p.2 = e.2)))

/-- The check of the list `D` against the edges `E`. -/
private def domCheck (E : List (ℕ × ℕ)) (D : Certificate) : Bool :=
  E.all (edgeCovered D) && D.all (pairClose E) && E.all fun e => D.all (pairUnique D e)

private theorem named_iff {D : Certificate} {y : ℕ} : named D y = true ↔ ∃ p ∈ D, p.2 = y := by
  simp [named]

private theorem adj_iff {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, E)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

private theorem pairUnique_iff {D : Certificate} {e p : ℕ × ℕ} :
    pairUnique D e p = true ↔ (p.1 = e.1 ∨ p.1 = e.2) →
      (named D e.1 = true → p.2 = e.1) ∧ (named D e.2 = true → p.2 = e.2) := by
  unfold pairUnique
  cases named D e.1 <;> cases named D e.2 <;> simp <;> tauto

/-- **Soundness.** On a well-formed instance, a passing list gives an efficient dominating set:
the vertices that `D` names, together with the vertices on no edge. -/
private theorem domCheck_sound {n : ℕ} {E : List (ℕ × ℕ)} {D : Certificate}
    (hw : WellFormed (n, E)) (h : domCheck E D = true) : EfficientDominationFeasible (n, E) := by
  classical
  simp only [domCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hcov, hclose⟩, huniq⟩ := h
  -- A pair `p = (v, u)` with `v` on the edge `e` has `u = y` for each endpoint `y` of `e` that
  -- `D` names.
  have key : ∀ e ∈ E, ∀ p ∈ D, ∀ y, (p.1 = e.1 ∨ p.1 = e.2) → (y = e.1 ∨ y = e.2) →
      named D y = true → p.2 = y := by
    intro e he p hp y hpe hye hy
    have hu := pairUnique_iff.mp (huniq e he p hp) hpe
    rcases hye with rfl | rfl
    · exact hu.1 hy
    · exact hu.2 hy
  let S : Finset (Fin n) := Finset.univ.filter fun v =>
    named D v.val = true ∨ ¬ ∃ e ∈ E, e.1 = v.val ∨ e.2 = v.val
  refine ⟨S, fun v => ?_⟩
  by_cases hv : ∃ e ∈ E, e.1 = v.val ∨ e.2 = v.val
  · obtain ⟨e, he, hev⟩ := hv
    -- Some pair `p = (v, u)` of `D` starts at `v`.
    obtain ⟨p, hp, hpv⟩ : ∃ p ∈ D, p.1 = v.val := by
      have hc := hcov e he
      simp only [edgeCovered, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
      rcases hev with hev | hev
      · exact hev ▸ hc.1
      · exact hev ▸ hc.2
    have hcl := hclose p hp
    simp only [pairClose, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true] at hcl
    have hun : p.2 < n := by
      rcases hcl with hcl | ⟨e', he', ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact hcl ▸ hpv ▸ v.isLt
      · exact h₂ ▸ (hw.2 e' he').2.1
      · exact h₁ ▸ (hw.2 e' he').1
    let u : Fin n := ⟨p.2, hun⟩
    have hpu : named D u.val = true := named_iff.mpr ⟨p, hp, rfl⟩
    refine ⟨u, ⟨by simp [S, hpu], ?_⟩, ?_⟩
    · rcases hcl with hcl | ⟨e', he', ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact Or.inl (Fin.ext (hcl.trans hpv))
      · refine Or.inr (adj_iff.mpr ⟨fun huv => (hw.2 e' he').2.2.1 ?_, Or.inr ?_⟩)
        · rw [h₁, h₂, hpv]; exact congrArg Fin.val huv.symm
        · have he'' : e' = (v.val, u.val) := Prod.ext (h₁.trans hpv) h₂
          exact he'' ▸ he'
      · refine Or.inr (adj_iff.mpr ⟨fun huv => (hw.2 e' he').2.2.1 ?_, Or.inl ?_⟩)
        · rw [h₁, h₂, hpv]; exact congrArg Fin.val huv
        · have he'' : e' = (u.val, v.val) := Prod.ext h₁ (h₂.trans hpv)
          exact he'' ▸ he'
    · rintro y ⟨hyS, hyv⟩
      apply Fin.ext
      rcases hyv with rfl | hadj
      · -- `v` itself is in the set, and it is on the edge `e`, so `D` names it.
        have hy : named D y.val = true := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
          rcases hyS with hyS | hyS
          · exact hyS
          · exact absurd ⟨e, he, hev⟩ hyS
        exact (key e he p hp y.val (hev.imp (fun h => hpv.trans h.symm) fun h => hpv.trans h.symm)
          (hev.imp Eq.symm Eq.symm) hy).symm
      · obtain ⟨-, hyv⟩ := adj_iff.mp hadj
        have hy : named D y.val = true := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
          rcases hyS with hyS | hyS
          · exact hyS
          · refine absurd ?_ hyS
            rcases hyv with hyv | hyv
            · exact ⟨_, hyv, Or.inl rfl⟩
            · exact ⟨_, hyv, Or.inr rfl⟩
        rcases hyv with hyv | hyv
        · exact (key _ hyv p hp y.val (Or.inr hpv) (Or.inl rfl) hy).symm
        · exact (key _ hyv p hp y.val (Or.inl hpv) (Or.inr rfl) hy).symm
  · -- A vertex on no edge dominates itself and nothing else.
    refine ⟨v, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hv⟩, Or.inl rfl⟩, ?_⟩
    rintro y ⟨-, rfl | hadj⟩
    · rfl
    · obtain ⟨-, hyv⟩ := adj_iff.mp hadj
      rcases hyv with hyv | hyv
      · exact absurd ⟨_, hyv, Or.inr rfl⟩ hv
      · exact absurd ⟨_, hyv, Or.inl rfl⟩ hv


/-- The list of a dominator map `dom`: the pairs `(v, dom v)` for both endpoints `v` of each edge,
edge by edge. -/
private def certificateOf (E : List (ℕ × ℕ)) (dom : ℕ → ℕ) : Certificate :=
  E.flatMap fun e => [(e.1, dom e.1), (e.2, dom e.2)]

private theorem mem_certificateOf {E : List (ℕ × ℕ)} {dom : ℕ → ℕ} {p : ℕ × ℕ} :
    p ∈ certificateOf E dom ↔ ∃ e ∈ E, p = (e.1, dom e.1) ∨ p = (e.2, dom e.2) := by
  simp [certificateOf]

/-- **Completeness.** On a well-formed instance, an efficient dominating set gives a passing list:
the pairs `(v, u)` for both endpoints `v` of each edge, with `u` the dominator of `v`. -/
private theorem domCheck_complete {n : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E))
    (hf : EfficientDominationFeasible (n, E)) :
    ∃ dom : ℕ → ℕ, (∀ v < n, dom v < n) ∧ domCheck E (certificateOf E dom) = true := by
  classical
  obtain ⟨S, hS⟩ := hf
  -- The dominator of a vertex `v < n`, and `0` for any other number.
  let dom : ℕ → ℕ := fun v => if h : v < n then ((hS ⟨v, h⟩).exists.choose : Fin n).val else 0
  have hdom : ∀ v (h : v < n), ∃ u : Fin n, dom v = u.val ∧ u ∈ S ∧
      (u = ⟨v, h⟩ ∨ (Graph (n, E)).Adj u ⟨v, h⟩) ∧
      ∀ y ∈ S, (y = ⟨v, h⟩ ∨ (Graph (n, E)).Adj y ⟨v, h⟩) → y = u := by
    intro v h
    obtain ⟨hmem, hcl⟩ := (hS ⟨v, h⟩).exists.choose_spec
    exact ⟨_, by simp [dom, h], hmem, hcl,
      fun y hy hyv => (hS ⟨v, h⟩).unique ⟨hy, hyv⟩ ⟨hmem, hcl⟩⟩
  -- The first entry of a pair is an endpoint, below `n`.
  have hfst : ∀ p ∈ certificateOf E dom, p.1 < n ∧ p.2 = dom p.1 := by
    intro p hp
    obtain ⟨e, he, rfl | rfl⟩ := mem_certificateOf.mp hp
    · exact ⟨(hw.2 e he).1, rfl⟩
    · exact ⟨(hw.2 e he).2.1, rfl⟩
  -- A named vertex is in `S`.
  have hnamed : ∀ y, named (certificateOf E dom) y = true →
      ∃ hy : y < n, (⟨y, hy⟩ : Fin n) ∈ S := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := named_iff.mp hy
    obtain ⟨hq₁, hq₂⟩ := hfst q hq
    obtain ⟨u, hu, huS, -⟩ := hdom q.1 hq₁
    rw [hq₂, hu]
    exact ⟨u.isLt, huS⟩
  refine ⟨dom, fun v hv => ?_, ?_⟩
  · obtain ⟨u, hu, -⟩ := hdom v hv
    exact hu ▸ u.isLt
  simp only [domCheck, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun e he => ?_, fun p hp => ?_⟩, fun e he p hp => ?_⟩
  · simp only [edgeCovered, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨⟨_, mem_certificateOf.mpr ⟨e, he, Or.inl rfl⟩, rfl⟩,
      ⟨_, mem_certificateOf.mpr ⟨e, he, Or.inr rfl⟩, rfl⟩⟩
  · obtain ⟨hp₁, hp₂⟩ := hfst p hp
    obtain ⟨u, hu, -, hcl, -⟩ := hdom p.1 hp₁
    simp only [pairClose, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true]
    rcases hcl with hcl | hcl
    · exact Or.inl (by rw [hp₂, hu, hcl])
    · obtain ⟨-, hadj⟩ := adj_iff.mp hcl
      rw [hp₂, hu]
      rcases hadj with hadj | hadj
      · exact Or.inr ⟨_, hadj, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨_, hadj, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨hp₁, hp₂⟩ := hfst p hp
    obtain ⟨u, hu, -, -, huniq⟩ := hdom p.1 hp₁
    rw [pairUnique_iff]
    intro hpe
    -- A named endpoint `y` of `e` is the dominator of `p.1`.
    have key : ∀ y, (y = e.1 ∨ y = e.2) → named (certificateOf E dom) y = true → p.2 = y := by
      intro y hye hy
      obtain ⟨hyn, hyS⟩ := hnamed y hy
      rw [hp₂, hu]
      refine (congrArg Fin.val (huniq ⟨y, hyn⟩ hyS ?_)).symm
      by_cases hyp : y = p.1
      · exact Or.inl (Fin.ext hyp)
      · refine Or.inr (adj_iff.mpr ⟨fun h => hyp (congrArg Fin.val h), ?_⟩)
        rcases hpe with hpe | hpe <;> rcases hye with hye | hye
        · exact absurd (hye.trans hpe.symm) hyp
        · exact Or.inr (show (p.1, y) ∈ E by rw [show (p.1, y) = e from Prod.ext hpe hye]; exact he)
        · exact Or.inl (show (y, p.1) ∈ E by rw [show (y, p.1) = e from Prod.ext hye hpe]; exact he)
        · exact absurd (hye.trans hpe.symm) hyp
    exact ⟨key e.1 (Or.inl rfl), key e.2 (Or.inr rfl)⟩

/-! ### The check on raw bit strings -/

/-- A pair `q` that starts at `y`, read on `delimit y ++ q`. -/
private def startsAtRaw (y q : List Bool) : Bool :=
  decide (decodeNat (firstFrame q) = decodeNat y)

/-- A pair `q` that names `y`, read on `delimit y ++ q`. -/
private def namesRaw (y q : List Bool) : Bool :=
  decide (decodeNat (afterFrame q) = decodeNat y)

/-- `edgeCovered` for the edge `e`, read on `delimit D ++ e`. -/
private def edgeCoveredRaw (D e : List Bool) : Bool :=
  anyF startsAtRaw (firstFrame e) D && anyF startsAtRaw (afterFrame e) D

/-- An edge `e` whose endpoints are the two entries of the pair `p`, read on `delimit p ++ e`. -/
private def joinsRaw (p e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame p))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame p)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame p)))

/-- `pairClose` for the pair `p`, read on `delimit E ++ p`. -/
private def pairCloseRaw (E p : List Bool) : Bool :=
  decide (decodeNat (afterFrame p) = decodeNat (firstFrame p)) || anyF joinsRaw p E

/-- `pairUnique` for the edge `e` and the pair `p`, read on `delimit (delimit e ++ D) ++ p`. -/
private def pairUniqueRaw (c p : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame p) = decodeNat (firstFrame (firstFrame c))) ||
      decide (decodeNat (firstFrame p) = decodeNat (afterFrame (firstFrame c)))) ||
    ((!anyF namesRaw (firstFrame (firstFrame c)) (afterFrame c) ||
        decide (decodeNat (afterFrame p) = decodeNat (firstFrame (firstFrame c)))) &&
      (!anyF namesRaw (afterFrame (firstFrame c)) (afterFrame c) ||
        decide (decodeNat (afterFrame p) = decodeNat (afterFrame (firstFrame c)))))

/-- `pairUnique` for the edge `e` and every pair of `D`, read on `delimit D ++ e`. -/
private def edgeUniqueRaw (D e : List Bool) : Bool :=
  allF pairUniqueRaw (delimit e ++ D) D

/-- `domCheck` on the raw edge list `E` and the raw list `D`. -/
private def domCheckRaw (E D : List Bool) : Bool :=
  allF edgeCoveredRaw D E && allF pairCloseRaw E D && allF edgeUniqueRaw D E

/-! ### The raw check reads the decoded check -/

private theorem natPair_of_decode {q : List Bool} {a b : ℕ} (h : bitDecode q = some (a, b)) :
    decodeNat (firstFrame q) = a ∧ decodeNat (afterFrame q) = b :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem startsAtRaw_eq {Dw : List Bool} {D : Certificate} (hD : bitDecode Dw = some D)
    (y : List Bool) : anyF startsAtRaw y Dw = D.any fun p => decide (p.1 = decodeNat y) := by
  refine anyF_decode hD fun q p hq => ?_
  obtain ⟨a, b⟩ := p
  simp only [startsAtRaw, (natPair_of_decode hq).1]

private theorem namesRaw_eq {Dw : List Bool} {D : Certificate} (hD : bitDecode Dw = some D)
    (y : List Bool) : anyF namesRaw y Dw = named D (decodeNat y) := by
  refine anyF_decode hD fun q p hq => ?_
  obtain ⟨a, b⟩ := p
  simp only [namesRaw, (natPair_of_decode hq).2]

private theorem edgeCoveredRaw_eq {Dw ew : List Bool} {D : Certificate} {e : ℕ × ℕ}
    (hD : bitDecode Dw = some D) (he : bitDecode ew = some e) :
    edgeCoveredRaw Dw ew = edgeCovered D e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨h₁, h₂⟩ := natPair_of_decode he
  simp only [edgeCoveredRaw, edgeCovered, startsAtRaw_eq hD, h₁, h₂]

private theorem pairCloseRaw_eq {Ew q : List Bool} {E : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (hq : bitDecode q = some p) :
    pairCloseRaw Ew q = pairClose E p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨h₁, h₂⟩ := natPair_of_decode hq
  simp only [pairCloseRaw, pairClose, h₁, h₂]
  congr 1
  refine anyF_decode hE fun r e hr => ?_
  obtain ⟨c, d⟩ := e
  obtain ⟨h₃, h₄⟩ := natPair_of_decode hr
  simp only [joinsRaw, h₁, h₂, h₃, h₄]

private theorem pairUniqueRaw_eq {Dw ew q : List Bool} {D : Certificate} {e p : ℕ × ℕ}
    (hD : bitDecode Dw = some D) (he : bitDecode ew = some e) (hq : bitDecode q = some p) :
    pairUniqueRaw (delimit ew ++ Dw) q = pairUnique D e p := by
  obtain ⟨a, b⟩ := e
  obtain ⟨c, d⟩ := p
  obtain ⟨h₁, h₂⟩ := natPair_of_decode he
  obtain ⟨h₃, h₄⟩ := natPair_of_decode hq
  simp only [pairUniqueRaw, pairUnique, firstFrame_delimit, afterFrame_delimit, namesRaw_eq hD,
    h₁, h₂, h₃, h₄]

private theorem edgeUniqueRaw_eq {Dw ew : List Bool} {D : Certificate} {e : ℕ × ℕ}
    (hD : bitDecode Dw = some D) (he : bitDecode ew = some e) :
    edgeUniqueRaw Dw ew = D.all (pairUnique D e) :=
  allF_decode hD fun _ _ hq => pairUniqueRaw_eq hD he hq

/-- On a decoded edge list and a decoded list of pairs, the raw check is the check. -/
private theorem domCheckRaw_eq {Ew Dw : List Bool} {E : List (ℕ × ℕ)} {D : Certificate}
    (hE : bitDecode Ew = some E) (hD : bitDecode Dw = some D) :
    domCheckRaw Ew Dw = domCheck E D := by
  simp only [domCheckRaw, domCheck]
  rw [allF_decode hE fun _ _ he => edgeCoveredRaw_eq hD he,
    allF_decode hD fun _ _ hq => pairCloseRaw_eq hE hq,
    allF_decode hE fun _ _ he => edgeUniqueRaw_eq hD he]

/-! ### The raw check is polynomial-time -/

private theorem polyDomCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => domCheckRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hStarts : IsPolyTime fun s => startsAtRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (hA.comp hF) hF
  have hNames : IsPolyTime fun s => namesRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (hA.comp hA) hF
  have hCov : IsPolyTime fun s => edgeCoveredRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hStarts (hA.comp hF) hF) (polyAnyF hStarts (hA.comp hA) hF)
  have hJoins : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hClose : IsPolyTime fun s => pairCloseRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hA.comp hA) (hA.comp hF)) (polyAnyF hJoins hA hF)
  have hp₁ := hA.comp hF
  have hp₂ := hA.comp hA
  have he₁ := (hF.comp hF).comp hF
  have he₂ := (hF.comp hF).comp hA
  have hd := hF.comp hA
  have hPair : IsPolyTime fun s => pairUniqueRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (combine Bool.or (polyNatEq hp₁ he₁) (polyNatEq hp₁ he₂)))
      (combine Bool.and
        (combine Bool.or (polyNotB (polyAnyF hNames he₁ hd)) (polyNatEq hp₂ he₁))
        (combine Bool.or (polyNotB (polyAnyF hNames he₂ hd)) (polyNatEq hp₂ he₂)))
  have hEdge : IsPolyTime fun s => edgeUniqueRaw (firstFrame s) (afterFrame s) :=
    polyAllF hPair (polyPack hA hF) hF
  exact combine Bool.and (combine Bool.and (polyAllF hCov hW hX) (polyAllF hClose hX hW))
    (polyAllF hEdge hW hX)

/-! ### Well-formedness through GRAPH COLORING -/

-- Glue that delegates well-formedness to the sparse GRAPH COLORING verifier: an instance `(n, E)`,
-- as a raw bit string, goes to the instance `(n, E, n)`, which GRAPH COLORING accepts exactly
-- when `(n, E)` is well formed, since every graph on `n` vertices is `n`-colorable. Membership
-- proofs for other problems on graphs given as `(n, E)` can delegate well-formedness the same
-- way; the glue is kept private here so that such proofs can later share one lemma.

/-- The instance `(n, E, n)` of GRAPH COLORING, written on the raw instance `(n, E)`. -/
private def toColoring (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)

private theorem polyToColoring : IsPolyTime toColoring :=
  polyPack polyFirstFrame (polyPack polyAfterFrame polyFirstFrame)

private theorem length_toColoring_le (x : List Bool) :
    (toColoring x).length ≤ 2 * x.length + 2 := by
  have := length_frames x
  simp only [toColoring, List.length_append, length_delimit]
  omega

private theorem decode_toColoring {x : List Bool} {i : EfficientDominationInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (toColoring x) = some (i.1, i.2, i.1) := by
  obtain ⟨n, E⟩ := i
  obtain ⟨hn, hE⟩ := decode_pair_fields hx
  have hin : (bitDecode (α := List (ℕ × ℕ) × ℕ) (delimit (afterFrame x) ++ firstFrame x)).isSome :=
    by simp [decode_pair_isSome, undelimit_delimit, firstFrame_delimit, afterFrame_delimit, hn, hE]
  have hout : (bitDecode (α := GraphColoring.GraphColoringInstance) (toColoring x)).isSome := by
    simp only [toColoring, decode_pair_isSome, undelimit_delimit, firstFrame_delimit,
      afterFrame_delimit, hn, hin, Option.isSome_some, Bool.and_self]
  obtain ⟨⟨a, b, c⟩, h⟩ := Option.isSome_iff_exists.mp hout
  obtain ⟨ha, hbc⟩ := decode_pair_fields h
  obtain ⟨hb, hc⟩ := decode_pair_fields hbc
  simp only [toColoring, firstFrame_delimit, afterFrame_delimit] at ha hb hc
  rw [h, Option.some.inj (ha.symm.trans hn), Option.some.inj (hb.symm.trans hE),
    Option.some.inj (hc.symm.trans hn)]

private theorem graphColoringDec_toColoring {x : List Bool} {i : EfficientDominationInstance}
    (hx : bitDecode x = some i) :
    GraphColoring.graphColoringDec (toColoring x) = true ↔ WellFormed i := by
  classical
  obtain ⟨n, E⟩ := i
  simp only [GraphColoring.graphColoringDec, decode_toColoring hx, decide_eq_true_eq]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hc := (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  rwa [Fintype.card_fin] at hc

private theorem wellFormed_of_gcCheck {x w : List Bool} {i : EfficientDominationInstance}
    (hx : bitDecode x = some i)
    (h : GraphColoring.Verification.gcCheck (toColoring x) w = true) : WellFormed i := by
  obtain ⟨n, E⟩ := i
  unfold GraphColoring.Verification.gcCheck at h
  rw [decode_toColoring hx] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none => simp [hw] at h
  | some cs =>
    rw [hw] at h
    exact (GraphColoring.Verification.sound h).1

/-! ### The verifier -/

/-- The verifier on an encoded instance `x` and a certificate `w = delimit w₁ ++ w₂`: `x` decodes,
`w₂` decodes as a list of pairs, `w₁` passes the GRAPH COLORING check of `(n, E, n)`, and `w₂`
passes the raw check. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := EfficientDominationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (toColoring q.1) (firstFrame q.2) &&
    domCheckRaw (afterFrame q.1) (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable EfficientDominationInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (hX.comp polyToColoring) (hW.comp polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and
    (combine Bool.and (hinst _ hX) (hcert _ (hW.comp polyAfterFrame))) hgc)
    (polyDomCheckRaw (hX.comp polyAfterFrame) (hW.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_certificateOf (E : List (ℕ × ℕ)) (dom : ℕ → ℕ) :
    (certificateOf E dom).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [certificateOf, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem length_encode_certificate_le {n : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E))
    {dom : ℕ → ℕ} (hdom : ∀ v < n, dom v < n) :
    (bitEncode (certificateOf E dom)).length ≤ 2 * E.length * (6 * n.size + 3) := by
  rw [GraphColoring.Verification.encoded_pairs_length, ← length_certificateOf E dom]
  have hle : ∀ t ∈ (certificateOf E dom).map fun p => 4 * p.1.size + 2 * p.2.size + 3,
      t ≤ 6 * n.size + 3 := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨e, he, rfl | rfl⟩ := mem_certificateOf.mp hp
    · have h₁ : e.1.size ≤ n.size := Nat.size_le_size (hw.2 e he).1.le
      have h₂ : (dom e.1).size ≤ n.size := Nat.size_le_size (hdom _ (hw.2 e he).1).le
      dsimp only
      omega
    · have h₁ : e.2.size ≤ n.size := Nat.size_le_size (hw.2 e he).2.1.le
      have h₂ : (dom e.2).size ≤ n.size := Nat.size_le_size (hdom _ (hw.2 e he).2.1).le
      dsimp only
      omega
  have := List.sum_le_length_nsmul _ _ hle
  simpa using this

/-- **EFFICIENT DOMINATION (PERFECT CODE) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem efficientDomination_mem_NP :
    efficientDominationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := EfficientDominationInstance) x with
  | none => simp [efficientDominationDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    obtain ⟨hn, hE⟩ := decode_pair_fields hx
    simp only [efficientDominationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w₁, hw₁, hc₁⟩ := (GraphColoring.Verification.graphColoringDec_iff _).mp
        ((graphColoringDec_toColoring hx).mpr hw)
      obtain ⟨dom, hdom, hd⟩ := domCheck_complete hw hf
      refine ⟨delimit w₁ ++ bitEncode (certificateOf E dom), ?_, ?_⟩
      · rw [GraphColoring.Verification.eval_witnessBound] at hw₁
        have hc := length_encode_certificate_le hw hdom
        have hl := length_toColoring_le x
        have hEx : E.length ≤ x.length :=
          Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
        have hsize : n.size ≤ x.length + 1 := by
          have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
          rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
            MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
            Option.some.inj hn] at h₁
          have h₂ := length_frames x
          omega
        have h₃ : 2 * E.length * (6 * n.size + 3) ≤ 2 * x.length * (6 * (x.length + 1) + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · simp only [verify, hx, Option.isSome_some, afterFrame_delimit, firstFrame_delimit,
          bitDecode_bitEncode, hc₁, domCheckRaw_eq hE (bitDecode_bitEncode _), hd, Bool.and_self]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨-, hD⟩, hc⟩, hdc⟩ := hv
      obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hD
      have hw := wellFormed_of_gcCheck hx hc
      exact ⟨hw, domCheck_sound hw (by rwa [domCheckRaw_eq hE hD] at hdc)⟩

end MetaMathlibExt.Complexity.NPComplete.EfficientDomination
