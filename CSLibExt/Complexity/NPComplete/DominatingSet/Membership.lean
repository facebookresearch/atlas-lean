/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Computability.Complexity.FramedCNF.Block
public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
public import CSLibExt.Computability.Complexity.PolynomialEncoding.NormalizeRun
public import CSLibExt.Computability.CookLevin
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.TuringMachine.BitOps
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.Linarith

/-!
# DOMINATING SET is in NP

MODULE_DOC_PLACEHOLDER
-/

@[expose] public section

/-!
## DOMINATING SET: a sparse certificate check

SPEC_DOC_PLACEHOLDER
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Rec recs pairOk allPairs pairOk_iff allPairs_iff pairOk_of_mem map_recs mem_es recs_map
    encoded_pairs_length colorOf)

/-- The conditions on one record `(u, v, a, b)`: `u, v < n`, `u ≠ v`, the color `b` of `v` is
`v` when the color `a` of `u` is `v`, and `a` is `u` when `b` is `u`. -/
def single (n : ℕ) (r : Rec) : Bool :=
  decide (r.1 < n) && decide (r.2.1 < n) && r.1 != r.2.1 &&
    (r.2.2.1 != r.2.1 || r.2.2.2 == r.2.1) && (r.2.2.2 != r.1 || r.2.2.1 == r.1)

/-- A record `(u, v, a, b)` is a link when the color `a` of `u` is `v` or the color `b` of `v` is
`u`. -/
def link (r : Rec) : Bool := r.2.2.1 == r.2.1 || r.2.2.2 == r.1

/-- The vertex that a link record links to the other endpoint: `u` when the color of `u` is `v`,
and `v` otherwise. -/
def linked (r : Rec) : ℕ := if r.2.2.1 = r.2.1 then r.1 else r.2.1

/-- The certificate check on decoded data. -/
def ok (n K : ℕ) (es cs : List (ℕ × ℕ)) : Bool :=
  es.length == cs.length && (recs es cs).all (single n) && allPairs (recs es cs) &&
    decide (n ≤ K + (recs es cs).countP link)

/-- The certificate check on bit strings: both decode and the decoded data pass `ok`. -/
def dsCheck (x w : List Bool) : Bool :=
  match bitDecode (α := DominatingSetInstance) x, bitDecode (α := List (ℕ × ℕ)) w with
  | some (n, es, K), some cs => ok n K es cs
  | _, _ => false

/-! ### Basic facts -/

theorem single_iff (n : ℕ) (r : Rec) : single n r = true ↔
    r.1 < n ∧ r.2.1 < n ∧ r.1 ≠ r.2.1 ∧ (r.2.2.1 = r.2.1 → r.2.2.2 = r.2.1) ∧
      (r.2.2.2 = r.1 → r.2.2.1 = r.1) := by
  simp only [single, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.or_eq_true,
    beq_iff_eq]
  tauto

/-- On records with distinct endpoints that pass `allPairs`, `colorOf` gives every endpoint the
color its record gives it. -/
theorem colorOf_rec {rs : List Rec} (hs : ∀ r ∈ rs, r.1 ≠ r.2.1) (hp : allPairs rs = true)
    {r : Rec} (hr : r ∈ rs) : colorOf rs r.1 = r.2.2.1 ∧ colorOf rs r.2.1 = r.2.2.2 := by
  have huv := hs r hr
  constructor
  · unfold colorOf
    cases hf : rs.find? (fun r' => r'.1 == r.1 || r'.2.1 == r.1) with
    | none =>
      have := List.find?_eq_none.1 hf r hr
      simp at this
    | some r' =>
      have hr' := List.mem_of_find?_eq_some hf
      have hq := List.find?_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hq
      by_cases he : r' = r
      · subst he
        simp
      · have hpo := (pairOk_iff r' r).1 (pairOk_of_mem hp hr' hr he)
        dsimp only
        split_ifs with h₁
        · exact hpo.2.2.1 h₁
        · exact hpo.2.2.2.2.1 (hq.resolve_left h₁)
  · unfold colorOf
    cases hf : rs.find? (fun r' => r'.1 == r.2.1 || r'.2.1 == r.2.1) with
    | none =>
      have := List.find?_eq_none.1 hf r hr
      simp at this
    | some r' =>
      have hr' := List.mem_of_find?_eq_some hf
      have hq := List.find?_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hq
      by_cases he : r' = r
      · subst he
        simp [huv]
      · have hpo := (pairOk_iff r' r).1 (pairOk_of_mem hp hr' hr he)
        dsimp only
        split_ifs with h₁
        · exact hpo.2.2.2.1 h₁
        · exact hpo.2.2.2.2.2 (hq.resolve_left h₁)

theorem nodup_of_allPairs {rs : List Rec} (hp : allPairs rs = true) : rs.Nodup :=
  ((allPairs_iff rs).1 hp).imp fun {r s} h hrs => by
    subst hrs
    exact ((pairOk_iff r r).1 h).1 ⟨rfl, rfl⟩

/-- The two endpoints of a link record are its linked vertex and the color of that vertex. -/
theorem link_ends {rs : List Rec} (hs : ∀ r ∈ rs, r.1 ≠ r.2.1) (hp : allPairs rs = true)
    {r : Rec} (hr : r ∈ rs) (hl : link r = true) :
    (r.1 = linked r ∧ r.2.1 = colorOf rs (linked r)) ∨
      (r.2.1 = linked r ∧ r.1 = colorOf rs (linked r)) := by
  obtain ⟨c₁, c₂⟩ := colorOf_rec hs hp hr
  simp only [link, Bool.or_eq_true, beq_iff_eq] at hl
  unfold linked
  split_ifs with h
  · exact Or.inl ⟨rfl, by rw [c₁, h]⟩
  · exact Or.inr ⟨rfl, by rw [c₂, hl.resolve_left h]⟩

/-- Two link records with the same linked vertex are equal. -/
theorem linked_inj {rs : List Rec} (hs : ∀ r ∈ rs, r.1 ≠ r.2.1) (hp : allPairs rs = true)
    {r s : Rec} (hr : r ∈ rs) (hs' : s ∈ rs) (hlr : link r = true) (hls : link s = true)
    (he : linked r = linked s) : r = s := by
  by_contra hne
  have hpo := (pairOk_iff r s).1 (pairOk_of_mem hp hr hs' hne)
  rcases link_ends hs hp hr hlr with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
    rcases link_ends hs hp hs' hls with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> rw [he] at a₁ a₂
  · exact hpo.1 ⟨a₁.trans b₁.symm, a₂.trans b₂.symm⟩
  · exact hpo.2.1 ⟨a₁.trans b₁.symm, a₂.trans b₂.symm⟩
  · exact hpo.2.1 ⟨a₂.trans b₂.symm, a₁.trans b₁.symm⟩
  · exact hpo.1 ⟨a₂.trans b₂.symm, a₁.trans b₁.symm⟩

/-- The color of a vertex that a link record names as a color is that vertex itself. -/
theorem colorOf_partner {n : ℕ} {rs : List Rec} (hs : ∀ r ∈ rs, single n r = true)
    (hp : allPairs rs = true) {r : Rec} (hr : r ∈ rs) (hl : link r = true) :
    colorOf rs (colorOf rs (linked r)) = colorOf rs (linked r) := by
  have hs' : ∀ r ∈ rs, r.1 ≠ r.2.1 := fun r hr => ((single_iff n r).1 (hs r hr)).2.2.1
  obtain ⟨-, -, -, h₁, h₂⟩ := (single_iff n r).1 (hs r hr)
  obtain ⟨c₁, c₂⟩ := colorOf_rec hs' hp hr
  simp only [link, Bool.or_eq_true, beq_iff_eq] at hl
  unfold linked
  split_ifs with h
  · rw [c₁, h, c₂, h₁ h]
  · rw [c₂, hl.resolve_left h, c₁, h₂ (hl.resolve_left h)]

/-- The vertices `v < n` outside a finite set of numbers below `n` are `n` minus its size. -/
theorem card_filter_not_mem {n : ℕ} {F : Finset ℕ} (hF : ∀ x ∈ F, x < n) :
    (Finset.univ.filter fun v : Fin n => v.val ∉ F).card = n - F.card := by
  have h₁ := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun v : Fin n => v.val ∈ F)
  have h₂ : (Finset.univ.filter fun v : Fin n => v.val ∈ F).card = F.card := by
    apply Finset.card_bij (fun v _ => v.val)
    · intro v hv
      simpa using hv
    · intro a _ b _ h
      exact Fin.ext h
    · intro x hx
      exact ⟨⟨x, hF x hx⟩, by simpa using hx, rfl⟩
  simp only [Finset.card_univ, Fintype.card_fin] at h₁
  omega

/-! ### Soundness -/

theorem sound {n K : ℕ} {es cs : List (ℕ × ℕ)} (h : ok n K es cs = true) :
    WellFormed (n, es, K) ∧ DominatingSetFeasible (n, es, K) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hs⟩, hp⟩, hc⟩ := h
  have hmap := map_recs es cs hlen
  have hs₁ : ∀ r ∈ recs es cs, r.1 ≠ r.2.1 := fun r hr => ((single_iff n r).1 (hs r hr)).2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hmap]
    exact ((allPairs_iff _).1 hp).map _ fun r s hrs hEq => by
      have := (pairOk_iff r s).1 hrs
      simp only [Prod.mk.injEq] at hEq
      exact this.1 hEq
  · intro e he
    obtain ⟨r, hr, h₁, h₂⟩ := mem_es hlen he
    obtain ⟨hu, hv, huv, -, -⟩ := (single_iff n r).1 (hs r hr)
    refine ⟨h₁ ▸ hu, h₂ ▸ hv, fun h' => huv (h₁.trans (h'.trans h₂.symm)), fun hrev => ?_⟩
    obtain ⟨s, hs', g₁, g₂⟩ := mem_es hlen hrev
    have hne : r ≠ s := by
      rintro rfl
      exact huv (h₁.trans g₂.symm)
    exact ((pairOk_iff r s).1 (pairOk_of_mem hp hr hs' hne)).2.1
      ⟨h₁.trans g₂.symm, h₂.trans g₁.symm⟩
  · set rs := recs es cs with hrs
    let L := rs.filter fun r => link r
    let F : Finset ℕ := (L.map linked).toFinset
    have hL : ∀ r ∈ L, r ∈ rs ∧ link r = true := fun r hr => by
      simpa [L] using hr
    have hnd : (L.map linked).Nodup := by
      refine List.Nodup.map_on (fun r hr s hs' he => ?_) ((nodup_of_allPairs hp).filter _)
      exact linked_inj hs₁ hp (hL r hr).1 (hL s hs').1 (hL r hr).2 (hL s hs').2 he
    have hFc : F.card = rs.countP link := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map, List.countP_eq_length_filter]
    have hmem : ∀ x, x ∈ F ↔ ∃ r ∈ rs, link r = true ∧ linked r = x := fun x => by
      simp only [F, L, List.mem_toFinset, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨r, ⟨h₁, h₂⟩, h₃⟩
        exact ⟨r, h₁, h₂, h₃⟩
      · rintro ⟨r, h₁, h₂, h₃⟩
        exact ⟨r, ⟨h₁, h₂⟩, h₃⟩
    have hlt : ∀ r ∈ rs, linked r < n := fun r hr => by
      obtain ⟨hu, hv, -⟩ := (single_iff n r).1 (hs r hr)
      unfold linked
      split_ifs
      · exact hu
      · exact hv
    have hFn : ∀ x ∈ F, x < n := fun x hx => by
      obtain ⟨r, hr, -, rfl⟩ := (hmem x).1 hx
      exact hlt r hr
    refine ⟨Finset.univ.filter fun v : Fin n => v.val ∉ F, ?_, fun v => ?_⟩
    · show (Finset.univ.filter fun v : Fin n => v.val ∉ F).card ≤ K
      rw [card_filter_not_mem hFn, hFc]
      omega
    · by_cases hv : v.val ∈ F
      · obtain ⟨r, hr, hl, hrv⟩ := (hmem _).1 hv
        obtain ⟨y, hy⟩ : ∃ y, colorOf rs (linked r) = y := ⟨_, rfl⟩
        have hyy : colorOf rs y = y := by
          rw [← hy]
          exact colorOf_partner hs hp hr hl
        have hends := link_ends hs₁ hp hr hl
        rw [hy, hrv] at hends
        obtain ⟨hu, hv', -⟩ := (single_iff n r).1 (hs r hr)
        have hyn : y < n := by
          rcases hends with ⟨-, h₂⟩ | ⟨-, h₂⟩
          · rw [← h₂]
            exact hv'
          · rw [← h₂]
            exact hu
        have hyF : y ∉ F := by
          intro hyF
          obtain ⟨s, hs', hls, hsy⟩ := (hmem y).1 hyF
          have hne := hs₁ s hs'
          have hse := link_ends hs₁ hp hs' hls
          rw [hsy, hyy] at hse
          rcases hse with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
          · exact hne (g₁.trans g₂.symm)
          · exact hne (g₂.trans g₁.symm)
        refine Or.inr ⟨⟨y, hyn⟩, by simpa using hyF, ?_⟩
        have hre : (r.1, r.2.1) ∈ es := by
          rw [← hmap]
          exact List.mem_map.2 ⟨r, hr, rfl⟩
        change (⟨y, hyn⟩ : Fin n) ≠ v ∧ ((y, v.val) ∈ es ∨ (v.val, y) ∈ es)
        refine ⟨fun h => hyF (by rw [show y = v.val from congrArg Fin.val h]; exact hv), ?_⟩
        rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · right
          rw [← h₁, ← h₂]
          exact hre
        · left
          rw [← h₁, ← h₂]
          exact hre
      · exact Or.inl (by simpa using hv)

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification
/-!
## DOMINATING SET: completeness of the certificate and the NP characterization
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Rec recs pairOk allPairs pairOk_iff allPairs_iff recs_map encoded_pairs_length)

theorem complete {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K))
    (hf : DominatingSetFeasible (n, es, K)) :
    ∃ cs : List (ℕ × ℕ), ok n K es cs = true ∧ cs.length = es.length ∧
      ∀ c ∈ cs, c.1 ∈ es.map Prod.fst ++ es.map Prod.snd ∧
        c.2 ∈ es.map Prod.fst ++ es.map Prod.snd := by
  classical
  obtain ⟨S, hSK, hdom⟩ := hf
  obtain ⟨hnd, hwf⟩ := hw
  have hd : ∀ v : Fin n, v ∉ S → ∃ u ∈ S, (Graph (n, es, K)).Adj u v := fun v hv =>
    (hdom v).resolve_left hv
  let d : ∀ v : Fin n, v ∉ S → Fin n := fun v hv => Classical.choose (hd v hv)
  have hdS : ∀ v hv, d v hv ∈ S := fun v hv => (Classical.choose_spec (hd v hv)).1
  have hdA : ∀ v hv, d v hv ≠ v ∧ (((d v hv).val, v.val) ∈ es ∨ (v.val, (d v hv).val) ∈ es) :=
    fun v hv => (Classical.choose_spec (hd v hv)).2
  let col : ℕ → ℕ := fun x =>
    if h : x < n then (if hx : (⟨x, h⟩ : Fin n) ∈ S then x else (d ⟨x, h⟩ hx).val) else x
  have hcol_in : ∀ x (h : x < n), (⟨x, h⟩ : Fin n) ∈ S → col x = x := fun x h hx => by
    simp only [col, h, hx, ↓reduceDIte]
  have hcol_out : ∀ x (h : x < n) (hx : (⟨x, h⟩ : Fin n) ∉ S), col x = (d ⟨x, h⟩ hx).val :=
    fun x h hx => by simp only [col, h, hx, ↓reduceDIte]
  have hcol_link : ∀ x y, x < n → y < n → col x = y → x ≠ y → col y = y := by
    intro x y hx hy hxy hne
    by_cases hS : (⟨x, hx⟩ : Fin n) ∈ S
    · exact absurd ((hcol_in x hx hS).symm.trans hxy) hne
    · rw [hcol_out x hx hS] at hxy
      have : (⟨y, hy⟩ : Fin n) = d ⟨x, hx⟩ hS := Fin.ext hxy.symm
      exact hcol_in y hy (this ▸ hdS _ hS)
  have hends : ∀ x ∈ es.map Prod.fst ++ es.map Prod.snd,
      col x ∈ es.map Prod.fst ++ es.map Prod.snd := by
    intro x hx
    have hxn : x < n := by
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact (hwf e he).1
      · exact (hwf e he).2.1
    by_cases hS : (⟨x, hxn⟩ : Fin n) ∈ S
    · rw [hcol_in x hxn hS]
      exact hx
    · rw [hcol_out x hxn hS]
      simp only [List.mem_append, List.mem_map]
      rcases (hdA _ hS).2 with h | h
      · exact Or.inl ⟨_, h, rfl⟩
      · exact Or.inr ⟨_, h, rfl⟩
  let g : ℕ × ℕ → ℕ × ℕ := fun e => (col e.1, col e.2)
  refine ⟨es.map g, ?_, by simp, ?_⟩
  · simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, recs_map,
      List.length_map, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hu, hv, huv, -⟩ := hwf e he
      rw [single_iff]
      exact ⟨hu, hv, huv, fun h => hcol_link _ _ hu hv h huv,
        fun h => hcol_link _ _ hv hu h (Ne.symm huv)⟩
    · rw [allPairs_iff, List.pairwise_map]
      refine hnd.imp_of_mem fun {e e'} he he' hne => ?_
      rw [pairOk_iff]
      dsimp only
      refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, fun h => by simp only [g, h],
        fun h => by simp only [g, h], fun h => by simp only [g, h], fun h => by simp only [g, h]⟩
      have := (hwf e' he').2.2.2
      apply this
      have : (e'.2, e'.1) = e := Prod.ext h.1.symm h.2.symm
      rw [this]
      exact he
    · let p : ℕ × ℕ → Bool := fun e => col e.1 == e.2 || col e.2 == e.1
      have hcount : (es.map fun e => (e.1, e.2, (g e).1, (g e).2)).countP link =
          es.countP p := by
        rw [List.countP_map]
        rfl
      rw [hcount]
      let φ : Fin n → ℕ × ℕ := fun v =>
        if hv : v ∈ S then (v.val, v.val) else
          if (v.val, (d v hv).val) ∈ es then (v.val, (d v hv).val) else ((d v hv).val, v.val)
      have hφ : ∀ v ∈ Sᶜ, φ v ∈ (es.filter p).toFinset := by
        intro v hv
        rw [Finset.mem_compl] at hv
        rw [List.mem_toFinset, List.mem_filter]
        have hcv : col v.val = (d v hv).val := hcol_out v.val v.isLt hv
        simp only [φ, hv, ↓reduceDIte]
        split_ifs with h
        · exact ⟨h, by simp [p, hcv]⟩
        · exact ⟨(hdA v hv).2.resolve_right h, by simp [p, hcv]⟩
      have hinj : Set.InjOn φ (Sᶜ : Finset (Fin n)) := by
        intro v hv v' hv' he
        simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe] at hv hv'
        simp only [φ, hv, hv', ↓reduceDIte] at he
        split_ifs at he with h₁ h₂ h₂
        · exact Fin.ext (Prod.ext_iff.1 he).1
        · exact absurd ((Fin.ext (Prod.ext_iff.1 he).1 : v = d v' hv') ▸ hdS v' hv') hv
        · exact absurd ((Fin.ext (Prod.ext_iff.1 he).1.symm : v' = d v hv) ▸ hdS v hv) hv'
        · exact Fin.ext (Prod.ext_iff.1 he).2
      have h₁ := Finset.card_le_card_of_injOn φ hφ hinj
      have h₂ := List.toFinset_card_le (es.filter p)
      have h₃ := Finset.card_compl S
      rw [List.countP_eq_length_filter]
      simp only [Fintype.card_fin] at h₃
      have h₄ := Finset.card_le_univ S
      simp only [Fintype.card_fin] at h₄
      have hSK' : S.card ≤ K := hSK
      change n ≤ K + _
      omega
  · intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    exact ⟨hends _ (List.mem_append_left _ (List.mem_map_of_mem he)),
      hends _ (List.mem_append_right _ (List.mem_map_of_mem he))⟩

theorem size_le_of_mem {y : ℕ} {us : List ℕ} (h : y ∈ us) : y.size ≤ (bitEncode us).length := by
  induction us with
  | nil => simp at h
  | cons u us ih =>
    change y.size ≤ (delimit (bitEncode u) ++ bitEncode us).length
    rw [List.length_append, length_delimit, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

theorem witness_length_le (cs : List (ℕ × ℕ)) (M : ℕ)
    (h : ∀ c ∈ cs, c.1.size ≤ M ∧ c.2.size ≤ M) :
    (bitEncode cs).length ≤ cs.length * (6 * M + 3) := by
  rw [encoded_pairs_length]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h₁ := (h c (by simp)).1
    have h₂ := (h c (by simp)).2
    have := ih fun d hd => h d (by simp [hd])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-- The endpoints of the edges of a decoded instance have sizes at most twice its length. -/
theorem endpoint_size_le {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hd : bitDecode (α := DominatingSetInstance) x = some (n, es, K)) :
    ∀ y ∈ es.map Prod.fst ++ es.map Prod.snd, y.size ≤ 2 * x.length := by
  obtain ⟨p, r, hx, -, hr⟩ := decoded_pair_parts hd
  obtain ⟨p₂, r₂, hr', hp₂, -⟩ := decoded_pair_parts hr
  have hproj := ListNatPair.projection_length_le hp₂
  have hlx : x.length = 2 * p.length + 1 + (2 * p₂.length + 1 + r₂.length) := by
    rw [hx, hr', List.length_append, List.length_append, length_delimit, length_delimit]
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · have := size_le_of_mem hy
    omega
  · have := size_le_of_mem hy
    omega

/-- The witness bound. -/
noncomputable def witnessBound : Polynomial ℕ := Polynomial.C 15 * (Polynomial.X + 1) ^ 2

theorem eval_witnessBound (n : ℕ) : witnessBound.eval n = 15 * (n + 1) ^ 2 := by
  simp [witnessBound]

theorem dominatingSetDec_iff (x : List Bool) : dominatingSetDec x = true ↔
    ∃ w : List Bool, w.length ≤ witnessBound.eval x.length ∧ dsCheck x w = true := by
  rw [eval_witnessBound]
  constructor
  · intro hx
    unfold dominatingSetDec at hx
    cases hd : bitDecode (α := DominatingSetInstance) x with
    | none => rw [hd] at hx; simp at hx
    | some i =>
      obtain ⟨n, es, K⟩ := i
      rw [hd] at hx
      simp only [decide_eq_true_eq] at hx
      obtain ⟨hw, hf⟩ := hx
      obtain ⟨cs, hok, hlen, hb⟩ := complete hw hf
      have hm : es.length ≤ x.length := decoded_middle_list_length_le hd
      have hs := endpoint_size_le hd
      refine ⟨bitEncode cs, ?_, ?_⟩
      · have := witness_length_le cs (2 * x.length) fun c hc =>
          ⟨hs _ (hb c hc).1, hs _ (hb c hc).2⟩
        rw [hlen] at this
        nlinarith
      · rw [dsCheck, hd, bitDecode_bitEncode]
        exact hok
  · rintro ⟨w, -, hc⟩
    unfold dsCheck at hc
    cases hd : bitDecode (α := DominatingSetInstance) x with
    | none => rw [hd] at hc; simp at hc
    | some i =>
      obtain ⟨n, es, K⟩ := i
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => rw [hd, hw] at hc; simp at hc
      | some cs =>
        rw [hd, hw] at hc
        unfold dominatingSetDec
        rw [hd]
        simp only [decide_eq_true_eq]
        exact sound hc

theorem dominatingSetDec_mem_NP_of_isPolyTime
    (h : MetaMathlibExt.ComplexityTheory.IsPolyTime fun q : List Bool × List Bool =>
      dsCheck q.1 q.2) :
    dominatingSetDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  ⟨witnessBound, fun q => dsCheck q.1 q.2, h, fun x => dominatingSetDec_iff x⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification
