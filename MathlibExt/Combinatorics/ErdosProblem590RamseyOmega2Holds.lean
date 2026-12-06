/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.SetTheory.Cardinal.SimpleGraph
public import Mathlib.SetTheory.Ordinal.Exponential
import MathlibExt.Combinatorics.InfiniteRamsey
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Erdős Problem 590: the `ω²` Ramsey statement

This module defines `ramseyOmega2` and proves `ramseyOmega2_holds` by thinning a
pair coloring with the infinite Ramsey theorem and excluding blue triangles in
five endpoint-order patterns. An order embedding identifies the resulting red
clique with `ω²`.

Ported from FormalConjectures `ErdosProblems/590.lean` (the `two` variant).
The result is due to Specker [Sp57]. Source: Erdős Problems #590,
https://www.erdosproblems.com/590. `OrdinalCardinalRamsey` is MathlibExt's
(ported from FormalConjectures' `FormalConjecturesForMathlib`).
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace MathlibExt.Combinatorics.ErdosProblem590Wanted

/-- The `ω^2` Ramsey statement (established). -/
def ramseyOmega2 : Prop :=
  OrdinalCardinalRamsey (ω ^ 2 : Ordinal.{u}) (ω ^ 2 : Ordinal.{u}) (3 : Cardinal.{u})

private theorem canonical (G : SimpleGraph (ℕ × ℕ)) :
    ∃ e : ℕ ↪o ℕ, ∀ f g : Fin 4 → ℕ, StrictMono f → StrictMono g →
      ∀ a b c d : Fin 4,
        G.Adj (e (f a), e (f b)) (e (f c), e (f d)) ↔
          G.Adj (e (g a), e (g b)) (e (g c), e (g d)) := by
  classical
  let χ (s : Finset ℕ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool :=
    if hs : s.card = 4 then fun a b c d ↦
      decide (G.Adj (s.orderEmbOfFin hs a, s.orderEmbOfFin hs b)
        (s.orderEmbOfFin hs c, s.orderEmbOfFin hs d))
    else fun _ _ _ _ ↦ false
  obtain ⟨H, _, hH, col, hcol⟩ :=
    MetaMathlibExt.infinite_ramsey Set.infinite_univ 4 χ
  let e : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono (Nat.nth H.Mem) (Nat.nth_strictMono hH)
  have he (n : ℕ) : e n ∈ H := Nat.nth_mem_of_infinite hH n
  have hc (f : Fin 4 → ℕ) (hf : StrictMono f) :
      (fun a b c d ↦ decide (G.Adj (e (f a), e (f b)) (e (f c), e (f d)))) = col := by
    let s := Finset.univ.image (e ∘ f)
    have hs : s.card = 4 := by
      rw [Finset.card_image_of_injective _ (e.injective.comp hf.injective)]
      exact Fintype.card_fin 4
    have hsub : (s : Set ℕ) ⊆ H := by
      rintro _ hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact he (f i)
    have heq : e ∘ f = s.orderEmbOfFin hs :=
      Finset.orderEmbOfFin_unique hs (fun i ↦ Finset.mem_image.mpr ⟨i,
        Finset.mem_univ i, rfl⟩) (e.strictMono.comp hf)
    simpa only [χ, dite_eq_left hs, ← heq, Function.comp_apply] using hcol s hs hsub
  refine ⟨e, fun f g hf hg a b c d ↦ ?_⟩
  have hh := congrFun (congrFun (congrFun (congrFun
    ((hc f hf).trans (hc g hg).symm) a) b) c) d
  by_cases h : G.Adj (e (f a), e (f b)) (e (f c), e (f d)) <;>
    by_cases k : G.Adj (e (g a), e (g b)) (e (g c), e (g d)) <;> simp_all
private def quad (a b c d : ℕ) : Fin 4 → ℕ := ![a, b, c, d]
private theorem quad_mono {a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : StrictMono (quad a b c d) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact hab
  · exact hbc
  · exact hcd
private theorem patterns (G : SimpleGraph (ℕ × ℕ))
    (hG : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → False)
    (e : ℕ ↪o ℕ)
    (hc : ∀ f g : Fin 4 → ℕ, StrictMono f → StrictMono g → ∀ a b c d : Fin 4,
      G.Adj (e (f a), e (f b)) (e (f c), e (f d)) ↔
        G.Adj (e (g a), e (g b)) (e (g c), e (g d))) :
    (∀ a b c, a < b → b < c → ¬ G.Adj (e a, e b) (e a, e c)) ∧
    (∀ a b c, a < b → b < c → ¬ G.Adj (e a, e c) (e b, e c)) ∧
    (∀ a b c d, a < b → b < c → c < d → ¬ G.Adj (e a, e b) (e c, e d)) ∧
    (∀ a b c d, a < b → b < c → c < d → ¬ G.Adj (e a, e c) (e b, e d)) ∧
    (∀ a b c d, a < b → b < c → c < d → ¬ G.Adj (e a, e d) (e b, e c)) := by
  have transfer {a b c d p q r s : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
      (hpq : p < q) (hqr : q < r) (hrs : r < s) (i j k l : Fin 4) :=
    hc (quad a b c d) (quad p q r s) (quad_mono hab hbc hcd)
      (quad_mono hpq hqr hrs) i j k l
  have t012 (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d)
      (i j k l : Fin 4) := transfer hab hbc hcd (by decide : 0 < 1)
        (by decide : 1 < 2) (by decide : 2 < 3) i j k l
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc h
    have h01 : G.Adj (e 0, e 1) (e 0, e 2) :=
      (t012 a b c (c + 1) hab hbc (Nat.lt_succ_self c) 0 1 0 2).mp h
    have h02 : G.Adj (e 0, e 1) (e 0, e 3) :=
      (transfer (by decide : 0 < 1) (by decide : 1 < 3) (by decide : 3 < 4)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 1 0 2).mpr h01
    have h12 : G.Adj (e 0, e 2) (e 0, e 3) :=
      (transfer (by decide : 0 < 2) (by decide : 2 < 3) (by decide : 3 < 4)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 1 0 2).mpr h01
    exact hG _ _ _ h01 h12 h02
  · intro a b c hab hbc h
    have h01 : G.Adj (e 0, e 2) (e 1, e 2) :=
      (t012 a b c (c + 1) hab hbc (Nat.lt_succ_self c) 0 2 1 2).mp h
    have h02 : G.Adj (e 0, e 3) (e 1, e 3) :=
      (transfer (by decide : 0 < 1) (by decide : 1 < 3) (by decide : 3 < 4)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 2 1 2).mpr h01
    have h12 : G.Adj (e 1, e 3) (e 2, e 3) :=
      (transfer (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 4)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 2 1 2).mpr h01
    have h13 : G.Adj (e 0, e 3) (e 2, e 3) :=
      (transfer (by decide : 0 < 2) (by decide : 2 < 3) (by decide : 3 < 4)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 2 1 2).mpr h01
    exact hG _ _ _ h02 h12 h13
  · intro a b c d hab hbc hcd h
    have h01 : G.Adj (e 0, e 1) (e 2, e 3) := (t012 a b c d hab hbc hcd 0 1 2 3).mp h
    have h12 : G.Adj (e 2, e 3) (e 4, e 5) :=
      (transfer (by decide : 2 < 3) (by decide : 3 < 4) (by decide : 4 < 5)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 1 2 3).mpr h01
    have h02 : G.Adj (e 0, e 1) (e 4, e 5) :=
      (transfer (by decide : 0 < 1) (by decide : 1 < 4) (by decide : 4 < 5)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 1 2 3).mpr h01
    exact hG _ _ _ h01 h12 h02
  · intro a b c d hab hbc hcd h
    have h01 : G.Adj (e 0, e 2) (e 1, e 3) := (t012 a b c d hab hbc hcd 0 2 1 3).mp h
    have h02 : G.Adj (e 0, e 3) (e 1, e 4) :=
      (transfer (by decide : 0 < 1) (by decide : 1 < 3) (by decide : 3 < 4)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 2 1 3).mpr h01
    have h12 : G.Adj (e 1, e 4) (e 2, e 5) :=
      (transfer (by decide : 1 < 2) (by decide : 2 < 4) (by decide : 4 < 5)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 2 1 3).mpr h01
    have h13 : G.Adj (e 0, e 3) (e 2, e 5) :=
      (transfer (by decide : 0 < 2) (by decide : 2 < 3) (by decide : 3 < 5)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 2 1 3).mpr h01
    exact hG _ _ _ h02 h12 h13
  · intro a b c d hab hbc hcd h
    have h01 : G.Adj (e 0, e 3) (e 1, e 2) := (t012 a b c d hab hbc hcd 0 3 1 2).mp h
    have h02 : G.Adj (e 0, e 5) (e 1, e 4) :=
      (transfer (by decide : 0 < 1) (by decide : 1 < 4) (by decide : 4 < 5)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 3 1 2).mpr h01
    have h12 : G.Adj (e 1, e 4) (e 2, e 3) :=
      (transfer (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 4)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 3 1 2).mpr h01
    have h13 : G.Adj (e 0, e 5) (e 2, e 3) :=
      (transfer (by decide : 0 < 2) (by decide : 2 < 3) (by decide : 3 < 5)
        (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) 0 3 1 2).mpr h01
    exact hG _ _ _ h02 h12 h13
private theorem independent_grid (G : SimpleGraph (ℕ × ℕ))
    (hG : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → False) :
    ∃ e : ℕ ↪o ℕ, ∀ i j k l : ℕ,
      ¬ G.Adj (e (2 * i), e (2 * (i + j) + 1))
        (e (2 * k), e (2 * (k + l) + 1)) := by
  obtain ⟨e, hc⟩ := canonical G
  obtain ⟨hfirst, hsecond, hsep, hcross, hnest⟩ := patterns G hG e hc
  have ordered {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hac : a < c)
      (hbc : b ≠ c) : ¬ G.Adj (e a, e b) (e c, e d) := by
    rcases lt_trichotomy b c with h | h | h
    · exact hsep _ _ _ _ hab h hcd
    · exact (hbc h).elim
    · rcases lt_trichotomy b d with hbd | hbd | hbd
      · exact hcross _ _ _ _ hac h hbd
      · subst d
        exact hsecond _ _ _ hac h
      · exact hnest _ _ _ _ hac hcd hbd
  refine ⟨e, fun i j k l ↦ ?_⟩
  rcases lt_trichotomy i k with hik | hik | hik
  · exact ordered (by omega) (by omega) (by omega) (by omega)
  · subst k
    rcases lt_trichotomy j l with hjl | hjl | hjl
    · exact hfirst _ _ _ (by omega) (by omega)
    · subst l
      exact G.loopless.irrefl _
    · exact fun h ↦ hfirst _ _ _ (by omega) (by omega) h.symm
  · exact fun h ↦ ordered (by omega) (by omega) (by omega) (by omega) h.symm

private theorem grid_type : typeLT (ULift.{u} ℕ ×ₗ ULift.{u} ℕ) =
    (ω ^ 2 : Ordinal.{u}) := by
  simp [pow_two]
private noncomputable def grid_iso : (ULift.{u} ℕ ×ₗ ULift.{u} ℕ) ≃o
    (ω ^ 2 : Ordinal.{u}).ToType :=
  OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp
    (grid_type.trans (Ordinal.type_toType _).symm)))
private def thinning (e : ℕ ↪o ℕ) : (ULift.{u} ℕ ×ₗ ULift.{u} ℕ) ↪o
    (ULift.{u} ℕ ×ₗ ULift.{u} ℕ) :=
  OrderEmbedding.ofStrictMono
    (fun p ↦ toLex (⟨e (2 * (ofLex p).1.down)⟩,
      ⟨e (2 * ((ofLex p).1.down + (ofLex p).2.down) + 1)⟩)) (by
    intro x y h
    rw [Prod.Lex.lt_iff] at h ⊢
    rcases h with h | ⟨h, h'⟩
    · left
      exact e.strictMono (by change (ofLex x).1.down < (ofLex y).1.down at h; omega)
    · right
      constructor
      · exact congrArg (fun n : ULift.{u} ℕ ↦ (⟨e (2 * n.down)⟩ : ULift.{u} ℕ)) h
      · apply e.strictMono
        have hfst := congrArg ULift.down h
        change (ofLex x).2.down < (ofLex y).2.down at h'
        change 2 * ((ofLex x).1.down + (ofLex x).2.down) + 1 <
          2 * ((ofLex y).1.down + (ofLex y).2.down) + 1
        omega)
private theorem triangle_clique {α : Type u} (G : SimpleGraph α) {x y z : α}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    ∃ s : Set α, G.IsClique s ∧ #s = 3 := by
  classical
  have ht : G.IsNClique 3 ({x, y, z} : Finset α) :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩
  refine ⟨↑({x, y, z} : Finset α), ht.isClique, ?_⟩
  change #↥({x, y, z} : Finset α) = 3
  rw [Cardinal.mk_coe_finset, ht.card_eq]
  rfl

/--
Resolved true: Each target matches one recorded theorem: OrdinalCardinalRamsey is the 2-colour
pair partition relation (red clique of order type beta or blue clique of cardinality c).
ramseyFiniteCardinal for m = 0, 1, 2 is trivial and m >= 3 is Milner/Larson; noRamseyOmegaN is
itself the negative statement Specker proved, so its polarity is holds. All four hold. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target holds: Specker [Sp57]: omega^2 -> (omega^2, 3)^2, per erdosproblems.com/590. Source:
Erdős Problems #590, https://www.erdosproblems.com/590. Moved from
`OpenConjectures/Combinatorics/ErdosProblem590`.
-/
public theorem ramseyOmega2_holds : ramseyOmega2 := by
  intro red blue hcompl
  by_cases hblue : ∃ s, blue.IsClique s ∧ #s = 3
  · exact Or.inr hblue
  · left
    have htriangle : ∀ x y z, blue.Adj x y → blue.Adj y z → blue.Adj x z → False :=
      fun x y z hxy hyz hxz ↦ hblue (triangle_clique blue hxy hyz hxz)
    let iso := grid_iso
    let g (p : ℕ × ℕ) := iso (toLex (ULift.up p.1, ULift.up p.2))
    let G := blue.comap g
    obtain ⟨e, he⟩ := independent_grid G (fun x y z hxy hyz hxz ↦
      htriangle (g x) (g y) (g z) hxy hyz hxz)
    let f : _ ↪o _ := (thinning e).trans iso.toOrderEmbedding
    refine ⟨Set.range (fun x ↦ f x), ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      rw [hcompl.eq_compl, SimpleGraph.compl_adj]
      refine ⟨hne, ?_⟩
      exact he (ofLex x).1.down (ofLex x).2.down (ofLex y).1.down (ofLex y).2.down
    · exact f.orderIso.ordinalType_congr.symm.trans grid_type

end MathlibExt.Combinatorics.ErdosProblem590Wanted
