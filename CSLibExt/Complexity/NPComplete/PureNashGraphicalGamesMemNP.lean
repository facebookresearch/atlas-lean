/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PureNashGraphicalGamesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sections

/-!
# PURE NASH EQUILIBRIUM in graphical games (3-bounded neighbourhood) belongs to NP

A certificate is a triple `(σ, M, U)`: an action `σ p` for each player `p`, a bound `M`, and a
list `U` of the numbers below `M`. The check `check i (σ, M, U)` asks that the instance has a
player, that `U` lists `M` distinct numbers below `M`, so every number below `M`, and that `M` is at
least the number of players and every number of actions. Through `U` it then checks every player
`p`:

* `p` has an action, and at most three neighbours, which are distinct other players;
* every key of `p`'s table is a combined strategy of `p` and its neighbours, the keys are distinct
  and the table is not empty;
* replacing any entry of a key by any action of the corresponding player gives another key; with
  the previous item, the keys are exactly the combined strategies (`mem_of_closed`);
* `σ p` is an action of `p`, some cell has the key of `σ`, and every cell whose key gives the
  neighbours their actions in `σ` has at most its utility, so `p` cannot gain by deviating.

Numbers are only compared, and `U` gives the values to range over, so the check is short to run
even when the numbers of actions are large; a yes-instance's tables list at least as many cells
as actions, which keeps `U` short.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a pure
  Nash equilibrium, and a well-formed instance with a pure Nash equilibrium passes a certificate of
  at most `7 (|x| + 1)²` bits on an encoding `x` (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates it to
  `check`. Distinctness is the multiplicity check `FrameCount.countCheck` on the frames of the
  canonical codes of the numbers and keys, which the input may write in more than one way.
* `pureNashGraphicalGames_mem_NP`: PURE NASH EQUILIBRIUM in graphical games (3-bounded
  neighbourhood) belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PureNashGraphicalGames



open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)



/-! ### The check on decoded instances -/

/-- The certificate: an action for each player, a bound `M`, and a list of the numbers below `M`. -/
private abbrev Certificate := List ℕ × ℕ × List ℕ

/-- A key of player `p`'s table, for the scope `sc = p :: Neigh(p)`: as many entries as `sc`, the
entry for each member `q` of `sc` below `numActions i q`. -/
private def keyOk (i : PureNashGraphicalGamesInstance) (sc k : List ℕ) : Bool :=
  decide (k.length = sc.length) && (k.zip sc).all fun e => decide (e.1 < numActions i e.2)

/-- `k'` is `k` with its entry at position `j < 4` replaced by `v`, when keys have at most four
entries. -/
private def setOk (j : ℕ) (k k' : List ℕ) (v : ℕ) : Bool :=
  decide (k'.length = k.length) && decide (k'.getD j 0 = v) &&
    [0, 1, 2, 3].all fun m => decide (m = j) || decide (k'.getD m 0 = k.getD m 0)

/-- The keys of `tbl` are closed under replacing the entry at position `j` by any action of the
`j`-th member of the scope `sc`, listed in `U`. -/
private def closedOk (i : PureNashGraphicalGamesInstance) (U sc : List ℕ)
    (tbl : List (List ℕ × ℕ)) (j : ℕ) : Bool :=
  tbl.all fun e => !decide (j < e.1.length) || U.all fun v =>
    !decide (v < numActions i (sc.getD j 0)) || tbl.any fun e' => setOk j e.1 e'.1 v

/-- The actions `σ` of the members of `sc`, compared entry by entry with a key `k`. -/
private def keyEq (σ sc k : List ℕ) : Bool :=
  decide (k.length = sc.length) && (k.zip sc).all fun e => decide (e.1 = σ.getD e.2 0)

/-- Player `p`, with neighbours `nb` and table `tbl`, cannot improve on the actions `σ`: some cell
has the key of `σ`, and every cell whose key gives the neighbours their actions in `σ` has at most
its utility. -/
private def nashOk (σ : List ℕ) (p : ℕ) (nb : List ℕ) (tbl : List (List ℕ × ℕ)) : Bool :=
  tbl.any fun e => keyEq σ (p :: nb) e.1 &&
    tbl.all fun e' => !keyEq σ nb e'.1.tail || decide (e'.2 ≤ e.2)

/-- The check of player `p`. -/
private def playerOk (i : PureNashGraphicalGamesInstance) (σ : List ℕ) (M : ℕ) (U : List ℕ)
    (p : ℕ) : Bool :=
  decide (numActions i p ≠ 0) && decide (numActions i p ≤ M) &&
    (neighbours i p).all (fun q => decide (q < i.length) && decide (q ≠ p)) &&
    decide ((neighbours i p).length ≤ 3) && decide (neighbours i p).Nodup &&
    (table i p).all (fun e => keyOk i (scope i p) e.1) && decide ((table i p).map Prod.fst).Nodup &&
    !(table i p).isEmpty &&
    ([0, 1, 2, 3].all fun j => closedOk i U (scope i p) (table i p) j) &&
    decide (σ.getD p 0 < numActions i p) && nashOk σ p (neighbours i p) (table i p)

/-- The check of a certificate against a decoded instance. -/
private def check (i : PureNashGraphicalGamesInstance) (w : Certificate) : Bool :=
  !i.isEmpty && !decide (w.2.1 < i.length) && decide w.2.2.Nodup &&
    w.2.2.all (fun e => decide (e < w.2.1)) && decide (w.2.2.length = w.2.1) &&
    w.2.2.all fun p => !decide (p < i.length) || playerOk i w.1 w.2.1 w.2.2 p

/-! ### Soundness -/

-- A list of distinct numbers below `M` with `M` entries lists every number below `M`.
private theorem mem_of_nodup_of_lt {U : List ℕ} {M : ℕ} (hU : U.Nodup) (hlt : ∀ e ∈ U, e < M)
    (hlen : U.length = M) {v : ℕ} (hv : v < M) : v ∈ U := by
  classical
  by_contra hvU
  have hsub : U.toFinset ⊆ (Finset.range M).erase v := by
    intro e he
    rw [List.mem_toFinset] at he
    exact Finset.mem_erase.2 ⟨fun h => hvU (h ▸ he), Finset.mem_range.2 (hlt e he)⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hU, Finset.card_erase_of_mem (Finset.mem_range.2 hv),
    Finset.card_range] at this
  omega

-- A key passes `keyOk` exactly when it is a combined strategy.
private theorem keyOk_iff (i : PureNashGraphicalGamesInstance) (p : ℕ) (k : List ℕ) :
    keyOk i (scope i p) k = true ↔ k ∈ combinedStrategies i p := by
  rw [combinedStrategies, List.mem_sections, List.forall₂_map_right_iff, List.forall₂_iff_zip]
  simp only [keyOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact and_congr Iff.rfl ⟨fun h a b hab => h (a, b) hab, fun h e he => h he⟩

-- The sections of lists without repetitions have no repetitions.
private theorem nodup_sections : ∀ {L : List (List ℕ)}, (∀ l ∈ L, l.Nodup) → L.sections.Nodup
  | [], _ => by simp [List.sections]
  | l :: L, h => by
    simp only [List.sections, List.mem_cons, forall_eq_or_imp] at h ⊢
    refine List.nodup_flatMap.2 ⟨fun f _ => (h.1.map fun a b hab => by simpa using hab),
      (nodup_sections h.2).imp fun {f g} hfg => ?_⟩
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    exact hfg (List.cons.inj hb).2.symm

-- `setOk` describes replacing an entry of a key with at most four entries.
private theorem eq_set_of_setOk {j : ℕ} {k k' : List ℕ} {v : ℕ} (h : setOk j k k' v = true)
    (hk : k.length ≤ 4) (hj : j < k.length) : k' = k.set j v := by
  simp only [setOk, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.or_eq_true, Bool.and_true] at h
  obtain ⟨⟨hl, hv⟩, h0, h1, h2, h3⟩ := h
  apply List.ext_getElem (by simp [hl])
  intro m hm₁ hm₂
  rw [List.getElem_set]
  split_ifs with hjm
  · subst hjm
    rw [← hv, List.getD_eq_getElem]
  · have hm : m < k.length := by simpa [hl] using hm₁
    have key : k'.getD m 0 = k.getD m 0 := by
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simpa [Ne.symm hjm] using h0
      · simpa [Ne.symm hjm] using h1
      · simpa [Ne.symm hjm] using h2
      · simpa [Ne.symm hjm] using h3
    rwa [List.getD_eq_getElem _ _ hm₁, List.getD_eq_getElem _ _ hm] at key

-- Replacing the entry at position `m` of `t.take m ++ k.drop m` by that of `t`.
private theorem set_take_append_drop {t k : List ℕ} {m : ℕ} (hm : m < t.length)
    (hk : t.length = k.length) :
    (t.take m ++ k.drop m).set m t[m] = t.take (m + 1) ++ k.drop (m + 1) := by
  have hlen : (t.take m).length = m := List.length_take_of_le hm.le
  rw [List.set_append_right _ _ (by omega), hlen, Nat.sub_self,
    List.drop_eq_getElem_cons (by omega), List.set_cons_zero, List.take_add_one,
    List.getElem?_eq_getElem hm, Option.toList_some, List.append_assoc, List.singleton_append]

-- A nonempty list `K` of lists of length `s ≤ 4` that is closed under replacing any entry `j` by
-- any value below `A j` holds every list of length `s` with its entries `j` below `A j`.
private theorem mem_of_closed {K : List (List ℕ)} {s : ℕ} {A : ℕ → ℕ}
    (hlen : ∀ k ∈ K, k.length = s) {k₀ : List ℕ} (hk₀ : k₀ ∈ K)
    (hcl : ∀ j < s, ∀ k ∈ K, ∀ v < A j, k.set j v ∈ K)
    {t : List ℕ} (ht : t.length = s) (htA : ∀ j (h : j < t.length), t[j] < A j) : t ∈ K := by
  have step : ∀ m ≤ s, t.take m ++ k₀.drop m ∈ K := by
    intro m
    induction m with
    | zero => simpa using hk₀
    | succ m ih =>
      intro hm
      have hmt : m < t.length := by omega
      rw [← set_take_append_drop hmt (by rw [ht, hlen k₀ hk₀])]
      exact hcl m (by omega) _ (ih (by omega)) _ (htA m hmt)
  simpa [← ht, List.drop_eq_nil_of_le (by rw [hlen k₀ hk₀, ht] : k₀.length ≤ t.length)] using
    step s le_rfl

-- `keyEq` says that a key lists the actions of the members of the scope.
private theorem keyEq_iff (σ sc k : List ℕ) : keyEq σ sc k = true ↔ k = sc.map (σ.getD · 0) := by
  simp only [keyEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem (by simp [hl])
    intro m hm _
    have hm' : m < sc.length := hl ▸ hm
    have := h (k[m], sc[m]) (List.mem_iff_getElem.2 ⟨m, by simp [hm, hm'], by simp⟩)
    simpa using this
  · rintro rfl
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 he
    simp

-- With distinct keys, the lookup of a cell's key finds that cell.
private theorem lookup_eq_of_mem : ∀ {tbl : List (List ℕ × ℕ)}, (tbl.map Prod.fst).Nodup →
    ∀ {e : List ℕ × ℕ}, e ∈ tbl → tbl.lookup e.1 = some e.2
  | [], _, _, he => by simp at he
  | e₀ :: tbl, hnd, e, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 he with rfl | he
    · simp [List.lookup]
    · have hne : e.1 ≠ e₀.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem he)
      have hb : (e.1 == e₀.1) = false := by simpa using hne
      simp only [List.lookup, hb]
      exact lookup_eq_of_mem hnd.2 he

-- What `playerOk` says.
private theorem facts_of_playerOk {i : PureNashGraphicalGamesInstance} {σ : List ℕ} {M : ℕ}
    {U : List ℕ} {p : ℕ} (h : playerOk i σ M U p = true) :
    numActions i p ≠ 0 ∧ numActions i p ≤ M ∧
      (∀ q ∈ neighbours i p, q < i.length ∧ q ≠ p) ∧ (neighbours i p).length ≤ 3 ∧
      (neighbours i p).Nodup ∧ (∀ e ∈ table i p, keyOk i (scope i p) e.1 = true) ∧
      ((table i p).map Prod.fst).Nodup ∧ table i p ≠ [] ∧
      (∀ j ∈ [0, 1, 2, 3], closedOk i U (scope i p) (table i p) j = true) ∧
      σ.getD p 0 < numActions i p ∧ nashOk σ p (neighbours i p) (table i p) = true := by
  simp only [playerOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  tauto

-- On players, the actions of a profile read from a list are its entries.
private theorem profileActions_mk {i : PureNashGraphicalGamesInstance} {σ : List ℕ}
    (hσ : ∀ p < i.length, σ.getD p 0 < numActions i p) {q : ℕ} (hq : q < i.length) :
    profileActions i (fun p => ⟨σ.getD p 0, hσ p p.2⟩) q = σ.getD q 0 := by
  simp [profileActions, hq]

/-- **Soundness.** A passing certificate gives a well-formed instance with a pure Nash
equilibrium. -/
private theorem check_sound {i : PureNashGraphicalGamesInstance} {w : Certificate}
    (h : check i w = true) : WellFormed i ∧ PureNashGraphicalGamesFeasible i := by
  classical
  obtain ⟨σ, M, U⟩ := w
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨hne, hnM⟩, hUnd⟩, hUlt⟩, hUlen⟩, hpl⟩ := h
  have hU : ∀ v < M, v ∈ U := fun v hv => mem_of_nodup_of_lt hUnd hUlt hUlen hv
  have hP : ∀ p < i.length, playerOk i σ M U p = true := fun p hp =>
    (hpl p (hU p (by omega))).resolve_left (by omega)
  have hF := fun p (hp : p < i.length) => facts_of_playerOk (hP p hp)
  -- The members of a scope are players.
  have hsc : ∀ p < i.length, ∀ q ∈ scope i p, q < i.length := by
    intro p hp q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hp
    · exact ((hF p hp).2.2.1 q hq).1
  -- Every player's keys are exactly its combined strategies.
  have hperm : ∀ p < i.length, ((table i p).map Prod.fst).Perm (combinedStrategies i p) := by
    intro p hp
    obtain ⟨-, -, hnb, hnb3, -, hkey, hknd, htne, hcl, -, -⟩ := hF p hp
    have hcnd : (combinedStrategies i p).Nodup :=
      nodup_sections fun l hl => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
        exact List.nodup_range
    refine (List.perm_ext_iff_of_nodup hknd hcnd).2 fun t => ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
      exact (keyOk_iff i p e.1).1 (hkey e he)
    · have hlen : ∀ k ∈ (table i p).map Prod.fst, k.length = (scope i p).length := by
        intro k hk
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
        have := hkey e he
        simp only [keyOk, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ htne
      have hs : (scope i p).length ≤ 4 := by simp [scope]; omega
      have htk := (keyOk_iff i p t).2 ht
      simp only [keyOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htk
      refine mem_of_closed (A := fun j => numActions i ((scope i p).getD j 0)) hlen
        (List.mem_map_of_mem he₀) (fun j hj k hk v hv => ?_) htk.1 fun j hj => ?_
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
        have hj4 : j ∈ [0, 1, 2, 3] := by simp; omega
        have hc := hcl j hj4
        simp only [closedOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, not_lt, List.any_eq_true] at hc
        have hjl : j < e.1.length := by rw [hlen _ (List.mem_map_of_mem he)]; exact hj
        have hvM : v < M := by
          have hq := hsc p hp _ (List.getD_eq_getElem _ 0 hj ▸ List.getElem_mem hj)
          exact lt_of_lt_of_le hv ((hF _ hq).2.1)
        rcases hc e he with h | h
        · omega
        · rcases h v (hU v hvM) with h | ⟨e', he', hset⟩
          · simp only [List.getD_eq_getElem?_getD] at hv h; omega
          · rw [← eq_set_of_setOk hset (by rw [hlen _ (List.mem_map_of_mem he)]; exact hs) hjl]
            exact List.mem_map_of_mem he'
      · have := htk.2 (t[j], (scope i p)[j]'(htk.1 ▸ hj))
          (List.mem_iff_getElem.2 ⟨j, by simp [hj, htk.1 ▸ hj], by simp⟩)
        simpa [List.getElem?_eq_getElem (htk.1 ▸ hj)] using this
  refine ⟨⟨hne, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨ha, -, hnb, hnb3, hnd, -⟩ := hF p hp
    exact ⟨Nat.pos_of_ne_zero ha, hnd, hnb, hnb3, hperm p hp⟩
  · have hσ : ∀ p < i.length, σ.getD p 0 < numActions i p := fun p hp =>
      (hF p hp).2.2.2.2.2.2.2.2.2.1
    refine ⟨fun p => Nat.pos_of_ne_zero (hF p p.2).1, fun p => ⟨σ.getD p 0, hσ p p.2⟩, ?_⟩
    rw [MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le]
    intro p t
    obtain ⟨-, -, hnb, -, -, -, hknd, -, -, -, hnash⟩ := hF p p.2
    simp only [nashOk, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hnash
    obtain ⟨e, he, hkey, hle⟩ := hnash
    rw [keyEq_iff] at hkey
    have hσmap : (scope i p).map (profileActions i fun p => ⟨σ.getD p 0, hσ p p.2⟩) =
        (scope i p).map (σ.getD · 0) :=
      List.map_congr_left fun q hq => profileActions_mk hσ (hsc p p.2 q hq)
    have h1 : utility i p (profileActions i fun p => ⟨σ.getD p 0, hσ p p.2⟩) = e.2 := by
      rw [utility, hσmap]
      simp only [scope]
      rw [← hkey, lookup_eq_of_mem hknd he, Option.getD_some]
    -- The key of the deviation.
    set k' := (t : ℕ) :: (neighbours i p).map (σ.getD · 0) with hk'
    have hdev : (scope i p).map (profileActions i (Function.update
        (fun p => (⟨σ.getD p 0, hσ p p.2⟩ : Fin (numActions i p))) p t)) = k' := by
      simp only [scope, List.map_cons, hk']
      congr 1
      · simp [profileActions]
      · refine List.map_congr_left fun q hq => ?_
        have hq' := hnb q hq
        have hne : (⟨q, hq'.1⟩ : Fin i.length) ≠ p := fun h => hq'.2 (by rw [← h])
        simp [profileActions, hq'.1, Function.update_of_ne hne]
    have hk'mem : k' ∈ combinedStrategies i p := by
      rw [combinedStrategies, List.mem_sections, scope, List.map_cons, hk']
      refine List.Forall₂.cons (List.mem_range.2 t.2) ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun q hq => List.mem_range.2 (hσ q (hnb q hq).1)
    obtain ⟨e', he', he'k⟩ := List.mem_map.1 ((hperm p p.2).mem_iff.2 hk'mem)
    have h2 : utility i p (profileActions i (Function.update
        (fun p => (⟨σ.getD p 0, hσ p p.2⟩ : Fin (numActions i p))) p t)) = e'.2 := by
      rw [utility, hdev, ← he'k, lookup_eq_of_mem hknd he', Option.getD_some]
    simp only [game]
    rw [h1, h2]
    norm_cast
    refine (hle e' he').resolve_left ?_
    simp [keyEq_iff, he'k, hk']

/-! ### Completeness -/

-- Replacing an entry of a key gives a key that passes `setOk`.
private theorem setOk_set {j : ℕ} {k : List ℕ} {v : ℕ} (hj : j < k.length) :
    setOk j k (k.set j v) v = true := by
  simp only [setOk, Bool.and_eq_true, decide_eq_true_eq, List.length_set, true_and,
    List.all_eq_true, Bool.or_eq_true]
  refine ⟨by simp [List.getD_eq_getElem?_getD, hj], fun m _ => ?_⟩
  by_cases hm : m = j
  · exact Or.inl hm
  · right
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hm)]

-- Replacing the entry at position `j` of a combined strategy by an action of the `j`-th member of
-- the scope gives a combined strategy.
private theorem set_mem_combinedStrategies {i : PureNashGraphicalGamesInstance} {p : ℕ} {k : List ℕ}
    (hk : k ∈ combinedStrategies i p) {j v : ℕ}
    (hv : v < numActions i ((scope i p).getD j 0)) : k.set j v ∈ combinedStrategies i p := by
  rw [← keyOk_iff] at hk ⊢
  simp only [keyOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_set]
    at hk ⊢
  refine ⟨hk.1, fun e he => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 he
  simp only [List.length_zip, List.length_set, lt_min_iff] at hm
  simp only [List.getElem_zip, List.getElem_set]
  split_ifs with hjm
  · subst hjm
    simpa [List.getElem?_eq_getElem hm.2] using hv
  · exact hk.2 (k[m], (scope i p)[m]) (List.mem_iff_getElem.2 ⟨m, by simp [hm.1, hm.2], by simp⟩)

/-- **Completeness.** A well-formed instance with a pure Nash equilibrium `σ` passes the
certificate of `σ`. -/
private theorem check_complete {i : PureNashGraphicalGamesInstance} (hw : WellFormed i)
    {h : ∀ p : Fin i.length, 0 < numActions i p} {σ : ∀ p : Fin i.length, Fin (numActions i p)}
    (hσ : (game i h).IsNash σ) :
    check i (List.ofFn (fun p => (σ p : ℕ)), i.length + (i.map Prod.fst).sum,
      List.range (i.length + (i.map Prod.fst).sum)) = true := by
  classical
  obtain ⟨hne, hwf⟩ := hw
  set M := i.length + (i.map Prod.fst).sum with hM
  set σl := List.ofFn (fun p => (σ p : ℕ)) with hσl
  have hσl : ∀ q (hq : q < i.length), σl.getD q 0 = σ ⟨q, hq⟩ := by
    intro q hq
    simp [hσl, List.getD_eq_getElem?_getD, hq]
  have haM : ∀ p < i.length, numActions i p ≤ M := by
    intro p hp
    have : numActions i p ∈ i.map Prod.fst := by
      rw [numActions, List.getD_eq_getElem _ _ hp]
      exact List.mem_map_of_mem (List.getElem_mem hp)
    have := List.le_sum_of_mem this
    omega
  have hcnd : ∀ p, (combinedStrategies i p).Nodup := fun p =>
    nodup_sections fun l hl => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
      exact List.nodup_range
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.mem_range, List.nodup_range, List.length_range]
  refine ⟨⟨⟨⟨⟨hne, by omega⟩, trivial⟩, fun _ h => h⟩, trivial⟩, fun p _ => ?_⟩
  by_cases hp : p < i.length
  swap
  · exact Or.inl (by omega)
  right
  obtain ⟨ha, hnd, hnb, hnb3, hperm⟩ := hwf p hp
  have hknd : ((table i p).map Prod.fst).Nodup := hperm.nodup_iff.2 (hcnd p)
  have hsc : ∀ q ∈ scope i p, q < i.length := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hp
    · exact (hnb q hq).1
  have hσp : ∀ q (hq : q < i.length), σl.getD q 0 < numActions i q := fun q hq => by
    rw [hσl q hq]; exact (σ ⟨q, hq⟩).2
  simp only [playerOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Nat.pos_iff_ne_zero.1 ha, haM p hp⟩, fun q hq => ?_⟩, hnb3⟩, hnd⟩,
    fun e he => ?_⟩, hknd⟩, ?_⟩, fun j _ => ?_⟩, hσp p hp⟩, ?_⟩
  · simpa using hnb q hq
  · exact (keyOk_iff i p e.1).2 (hperm.subset (List.mem_map_of_mem he))
  · -- The table is not empty: the zero actions form a combined strategy.
    have h0 : (scope i p).map (fun _ => 0) ∈ combinedStrategies i p := by
      rw [combinedStrategies, List.mem_sections, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff, List.forall₂_same]
      exact fun q hq => List.mem_range.2 (h ⟨q, hsc q hq⟩)
    obtain ⟨e, he, -⟩ := List.mem_map.1 (hperm.mem_iff.2 h0)
    exact List.ne_nil_of_mem he
  · simp only [closedOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, List.any_eq_true]
    intro e he
    by_cases hj : j < e.1.length
    · refine Or.inr fun v _ => ?_
      by_cases hv : v < numActions i ((scope i p).getD j 0)
      · right
        have hk := hperm.subset (List.mem_map_of_mem he)
        obtain ⟨e', he', he'k⟩ :=
          List.mem_map.1 (hperm.mem_iff.2 (set_mem_combinedStrategies hk hv))
        exact ⟨e', he', he'k ▸ setOk_set hj⟩
      · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · simp only [nashOk, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    have hpa : ∀ q ∈ scope i p, profileActions i σ q = σl.getD q 0 := fun q hq => by
      rw [profileActions, dite_eq_left_of_eq_true (eq_true (hsc q hq)), hσl q (hsc q hq)]
    have hkσ : (scope i p).map (profileActions i σ) ∈ combinedStrategies i p := by
      rw [combinedStrategies, List.mem_sections, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff, List.forall₂_same]
      intro q hq
      rw [hpa q hq]
      exact List.mem_range.2 (hσp q (hsc q hq))
    obtain ⟨e, he, hek⟩ := List.mem_map.1 (hperm.mem_iff.2 hkσ)
    refine ⟨e, he, ?_, fun e' he' => ?_⟩
    · rw [keyEq_iff, hek]
      exact List.map_congr_left hpa
    · by_cases hk' : keyEq σl (neighbours i p) e'.1.tail = true
      · right
        rw [keyEq_iff] at hk'
        have hc := (keyOk_iff i p e'.1).2 (hperm.subset (List.mem_map_of_mem he'))
        simp only [keyOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨t, rest, het⟩ : ∃ t rest, e'.1 = t :: rest := by
          cases h' : e'.1 with
          | nil => simp [h', scope] at hc
          | cons t rest => exact ⟨t, rest, rfl⟩
        have ht : t < numActions i p := by
          have := hc.2 (t, p) (by rw [het]; simp [scope])
          simpa using this
        have hdev : (scope i p).map (profileActions i (Function.update σ ⟨p, hp⟩ ⟨t, ht⟩)) =
            e'.1 := by
          rw [het, scope, List.map_cons]
          rw [het] at hk'
          simp only [List.tail_cons] at hk'
          congr 1
          · simp [profileActions, hp]
          · rw [hk']
            refine List.map_congr_left fun q hq => ?_
            have hq' := hnb q hq
            have hne : (⟨q, hq'.1⟩ : Fin i.length) ≠ ⟨p, hp⟩ := fun h' => hq'.2 (by
              simpa using congrArg Fin.val h')
            rw [profileActions, dite_eq_left_of_eq_true (eq_true hq'.1), Function.update_of_ne hne,
              hσl q hq'.1]
        have hN := (MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le _ _).1 hσ
          ⟨p, hp⟩ ⟨t, ht⟩
        simp only [game, utility] at hN
        rw [hdev, lookup_eq_of_mem hknd he', Option.getD_some, ← hek,
          lookup_eq_of_mem hknd he, Option.getD_some] at hN
        exact_mod_cast hN
      · exact Or.inl (by simpa using hk')


/-! ### Canonical codes of natural numbers and keys -/

-- The scan of a raw payload of a natural number: it copies the bits, remembering the last one,
-- and appends `true` when the last bit is `false`.
private def natStep : Option Bool → Bool → Option Bool × List Bool := fun _ b => (some b, [b])

private def natFinish : Option Bool → List Bool := fun l => if l = some false then [true] else []

private theorem scan_natStep (p : List Bool) (l : Option Bool) :
    scan natStep natFinish l p = p ++ natFinish (p.getLast?.or l) := by
  induction p generalizing l with
  | nil => simp [scan]
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append, List.getLast?_cons]
    cases p.getLast? <;> rfl

-- The scan sends a raw payload to the canonical binary code of its value.
private theorem scan_natStep_none (p : List Bool) :
    scan natStep natFinish none p = encodeNat (decodeNat p) := by
  rw [scan_natStep, ← FramedCNF.normalizeNat_eq_encode_decode, FramedCNF.normalizeNat,
    Option.or_none]
  split_ifs with h <;> simp [natFinish, h]

-- The scan of a raw cell `δ(k) ++ u`: it copies the payload `k` of the first frame and ignores
-- what follows. The state records whether the frame is over and whether a payload bit is due.
private def firstStep : Bool × Bool → Bool → (Bool × Bool) × List Bool
  | (true, s), _ => ((true, s), [])
  | (false, true), e => ((false, false), [e])
  | (false, false), true => ((false, true), [])
  | (false, false), false => ((true, false), [])

private def firstFinish : Bool × Bool → List Bool := fun _ => []

private theorem scan_firstStep_done (s : Bool) :
    ∀ rest, scan firstStep firstFinish (true, s) rest = []
  | [] => rfl
  | _ :: rest => by simpa [scan, firstStep] using scan_firstStep_done s rest

private theorem scan_firstStep_frame (k rest : List Bool) :
    scan firstStep firstFinish (false, false) (delimit k ++ rest) = k := by
  induction k with
  | nil => simp [delimit, scan, firstStep, scan_firstStep_done]
  | cons e k ih => simp [delimit, scan, firstStep, ih]

-- A decoded list is the concatenation of the frames of raw payloads, one per element, each
-- decoding to its element.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

/-- The frames of the canonical codes of a list of natural numbers, read on its raw code. -/
private def normNats : List Bool → List Bool := frameMap natStep natFinish none

private theorem normNats_eq {r : List Bool} {ns : List ℕ} (h : bitDecode r = some ns) :
    normNats r = bitEncode ns := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  clear h
  rw [normNats, frameMap_frames]
  change _ = ((ns.map bitEncode).map delimit).flatten
  congr 1
  induction hf with
  | nil => rfl
  | cons hp _ ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih, scan_natStep_none,
      Option.some.inj hp]
    rfl

/-- The frames of the canonical codes of the keys of a table, read on its raw code. -/
private def normKeys (r : List Bool) : List Bool :=
  frameMap (frameStep natStep natFinish none) (fun _ => []) (false, none)
    (frameMap firstStep firstFinish (false, false) r)

private theorem normKeys_eq {r : List Bool} {tbl : List (List ℕ × ℕ)} (h : bitDecode r = some tbl) :
    normKeys r = ((tbl.map Prod.fst).map fun k => delimit (bitEncode k)).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  clear h
  have hq : (ps.map fun p => delimit (scan firstStep firstFinish (false, false) p)) =
      (ps.map (scan firstStep firstFinish (false, false))).map delimit := by
    simp [List.map_map, Function.comp_def]
  rw [normKeys, frameMap_frames, hq, frameMap_frames, List.map_map]
  clear hq
  congr 1
  induction hf with
  | nil => rfl
  | cons hp _ ih =>
    obtain ⟨kp, up, rfl, hkp, -⟩ := decoded_pair_parts hp
    simp only [List.map_cons, Function.comp_apply, ih, scan_firstStep_frame]
    rw [show scan (frameStep natStep natFinish none) (fun _ => []) (false, none) kp =
      normNats kp from rfl, normNats_eq hkp]

/-- A list of distinct values: the multiplicity check with the bound two on the frames of an
injective code. -/
private theorem countCheck_two {β : Type} [DecidableEq β] (l : List β) (f : β → List Bool)
    (hf : Function.Injective f) :
    FrameCount.countCheck false (l.map fun b => delimit (f b)).flatten [true, true] =
      decide l.Nodup := by
  have hm : (l.map fun b => delimit (f b)) = (l.map f).map delimit := by
    simp [List.map_map, Function.comp_def]
  rw [hm, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hf,
    List.length_cons, List.length_nil]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  refine ⟨fun h b => ?_, fun h b _ => ?_⟩
  · by_cases hb : b ∈ l
    · have := h b hb
      simp only [beq_iff_eq, decide_eq_false_iff_not, not_le] at this
      omega
    · simp [List.count_eq_zero_of_not_mem hb]
  · have := h b
    simp only [beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega


/-! ### Reading decoded lists on their raw codes -/

private theorem bitEncode_injective {β : Type} [BitstringEncoding β] :
    Function.Injective (bitEncode (α := β)) := fun a b h =>
  Option.some.inj (by rw [← bitDecode_bitEncode a, h, bitDecode_bitEncode])

private theorem countCheck_nats {r : List Bool} {ns : List ℕ} (h : bitDecode r = some ns) :
    FrameCount.countCheck false (normNats r) [true, true] = decide ns.Nodup := by
  rw [normNats_eq h]
  change FrameCount.countCheck false ((ns.map bitEncode).map delimit).flatten _ = _
  rw [List.map_map]
  exact countCheck_two ns (fun n => bitEncode n) bitEncode_injective

private theorem countCheck_keys {r : List Bool} {tbl : List (List ℕ × ℕ)}
    (h : bitDecode r = some tbl) :
    FrameCount.countCheck false (normKeys r) [true, true] = decide (tbl.map Prod.fst).Nodup := by
  rw [normKeys_eq h]
  exact countCheck_two _ (fun k => bitEncode k) bitEncode_injective

-- Beyond the decoded entries, `frameAt` reads the empty payload.
private theorem frameAt_eq_nil {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  simp only [frameAt, undelimitBlocks_flatten_delimit]
  exact List.getD_eq_default _ _ (hf.length_eq ▸ hj)

private theorem natAt {x : List Bool} {ns : List ℕ} (h : bitDecode x = some ns) (j : List Bool) :
    decodeNat (frameAt j x) = ns.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < ns.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact Option.some.inj (frameAt_decode h hj)
  · rw [frameAt_eq_nil h (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem decode_cons {a r : List Bool} {ns : List ℕ} (h : bitDecode r = some ns) :
    bitDecode (α := List ℕ) (delimit a ++ r) = some (decodeNat a :: ns) := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  change (undelimitBlocks ((a :: ps).map delimit).flatten).bind _ = _
  rw [undelimitBlocks_flatten_delimit]
  change (a :: ps).mapM bitDecode = _
  rw [List.mapM_cons]
  have : ps.mapM (bitDecode (α := ℕ)) = some ns := List.mapM_eq_some_iff_forall₂.2 hf
  simp [this]
  rfl

private theorem decode_afterFrame {k : List Bool} {ks : List ℕ} (h : bitDecode k = some ks) :
    bitDecode (α := List ℕ) (afterFrame k) = some ks.tail := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  cases hf with
  | nil => rfl
  | cons hp hf =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    change (undelimitBlocks _).bind _ = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.2 hf

private theorem isEmpty_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode x = some as) : x.isEmpty = as.isEmpty := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  cases hf with
  | nil => rfl
  | cons _ _ =>
    simp only [List.map_cons, List.flatten_cons, List.isEmpty_cons]
    cases h' : delimit _ with
    | nil => simpa [length_delimit] using congrArg List.length h'
    | cons _ _ => rfl

/-! ### The check on raw bit strings -/

/-- The raw number of actions of player `q` of the raw instance `X`. -/
private def actR (X q : List Bool) : List Bool := firstFrame (frameAt q X)

/-- The raw neighbours of player `q` of the raw instance `X`. -/
private def nbR (X q : List Bool) : List Bool := firstFrame (afterFrame (frameAt q X))

/-- The raw table of player `q` of the raw instance `X`. -/
private def tblR (X q : List Bool) : List Bool := afterFrame (afterFrame (frameAt q X))

private theorem player_raw {X : List Bool} {i : PureNashGraphicalGamesInstance}
    (hX : bitDecode X = some i) (q : List Bool) :
    decodeNat (actR X q) = numActions i (decodeNat q) ∧
      bitDecode (α := List ℕ) (nbR X q) = some (neighbours i (decodeNat q)) ∧
      bitDecode (α := List (List ℕ × ℕ)) (tblR X q) = some (table i (decodeNat q)) := by
  by_cases hq : decodeNat q < i.length
  · have hd := frameAt_decode hX hq
    simp only [numActions, neighbours, table, List.getD_eq_getElem _ _ hq]
    generalize i[decodeNat q] = pl at hd
    obtain ⟨a, nb, tbl⟩ := pl
    obtain ⟨ha, hrest⟩ := decode_pair_fields hd
    obtain ⟨hnb, htbl⟩ := decode_pair_fields hrest
    exact ⟨Option.some.inj ha, hnb, htbl⟩
  · rw [actR, nbR, tblR, frameAt_eq_nil hX (j := q) (by omega)]
    simp only [numActions, neighbours, table,
      List.getD_eq_default _ _ (by omega : i.length ≤ decodeNat q),
      firstFrame_nil, afterFrame_nil]
    exact ⟨rfl, rfl, rfl⟩

/-- A key `k`, read on `delimit X ++ SC` for the raw scope `SC`. -/
private def keyOkRaw (c k : List Bool) : Bool :=
  all2 (fun X kj q => decide (decodeNat kj < decodeNat (actR X q))) (firstFrame c) k (afterFrame c)

private theorem keyOkRaw_eq {X SC k : List Bool} {i : PureNashGraphicalGamesInstance}
    {sc ks : List ℕ}
    (hX : bitDecode X = some i) (hSC : bitDecode SC = some sc) (hk : bitDecode k = some ks) :
    keyOkRaw (delimit X ++ SC) k = keyOk i sc ks := by
  rw [keyOkRaw, firstFrame_delimit, afterFrame_delimit, keyOk]
  rw [all2_decode hk hSC fun a b x y ha hb => by
    rw [(player_raw hX b).1, Option.some.inj ha, Option.some.inj hb]]

/-- `k'` is `k` with the entry at position `j` replaced by `v`, read on `delimit k ++ v` and the
raw cell `e'` of `k'`. -/
private def setOkRaw (j : ℕ) (c e' : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] (firstFrame e') (firstFrame c) &&
    decide (decodeNat (frameAt (encodeNat j) (firstFrame e')) = decodeNat (afterFrame c)) &&
    [0, 1, 2, 3].all fun m => decide (m = j) ||
      decide (decodeNat (frameAt (encodeNat m) (firstFrame e')) =
        decodeNat (frameAt (encodeNat m) (firstFrame c)))

private theorem setOkRaw_eq (j : ℕ) {k v e' : List Bool} {ks : List ℕ} {cell : List ℕ × ℕ}
    (hk : bitDecode k = some ks) (he' : bitDecode e' = some cell) :
    setOkRaw j (delimit k ++ v) e' = setOk j ks cell.1 (decodeNat v) := by
  obtain ⟨hk', -⟩ := decode_pair_fields he'
  simp only [setOkRaw, setOk, firstFrame_delimit, afterFrame_delimit,
    all2_decode (P := fun _ _ _ => true) (Q := fun (_ : ℕ) (_ : ℕ) => true) hk' hk
      (fun _ _ _ _ _ _ => rfl), natAt hk',
    natAt hk, decode_encodeNat]
  rw [show ((cell.1.zip ks).all fun _ => true) = true from List.all_eq_true.2 fun _ _ => rfl,
    Bool.and_true]

/-- One value `v` of the closure check at position `j`, read on `delimit c ++ k` for the context
`c = delimit X ++ delimit U ++ delimit SC ++ T` and the raw key `k`. -/
private def closedVRaw (j : ℕ) (c v : List Bool) : Bool :=
  !decide (decodeNat v < decodeNat (actR (firstFrame (firstFrame c))
      (frameAt (encodeNat j) (firstFrame (afterFrame (afterFrame (firstFrame c))))))) ||
    anyF (setOkRaw j) (delimit (afterFrame c) ++ v)
      (afterFrame (afterFrame (afterFrame (firstFrame c))))

/-- The closure check at position `j` for one raw cell `e`, read on the context
`c = delimit X ++ delimit U ++ delimit SC ++ T`. -/
private def closedRaw (j : ℕ) (c e : List Bool) : Bool :=
  !frameLt (encodeNat j) (firstFrame e) ||
    allF (closedVRaw j) (delimit c ++ firstFrame e) (firstFrame (afterFrame c))

private theorem closedRaw_eq (j : ℕ) {X UR SC T : List Bool} {i : PureNashGraphicalGamesInstance}
    {U sc : List ℕ} {tbl : List (List ℕ × ℕ)} (hX : bitDecode X = some i)
    (hU : bitDecode UR = some U) (hSC : bitDecode SC = some sc) (hT : bitDecode T = some tbl) :
    allF (closedRaw j) (delimit X ++ (delimit UR ++ (delimit SC ++ T))) T =
      closedOk i U sc tbl j := by
  rw [closedOk, allF_decode hT]
  intro e cell he
  obtain ⟨hk, -⟩ := decode_pair_fields he
  simp only [closedRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hk,
    decode_encodeNat]
  congr 1
  rw [allF_decode hU]
  intro v n hv
  simp only [closedVRaw, firstFrame_delimit, afterFrame_delimit, (player_raw hX _).1, natAt hSC,
    decode_encodeNat, Option.some.inj hv]
  rw [anyF_decode hT fun e' cell' he' => setOkRaw_eq j hk he', Option.some.inj hv]

/-- The actions `σ` of the members of the raw scope `SC` against a raw key `k`, read on
`delimit σ ++ SC`. -/
private def keyEqRaw (c k : List Bool) : Bool :=
  all2 (fun σ kj q => decide (decodeNat kj = decodeNat (frameAt q σ))) (firstFrame c) k
    (afterFrame c)

private theorem keyEqRaw_eq {σR SC k : List Bool} {σ sc ks : List ℕ} (hσ : bitDecode σR = some σ)
    (hSC : bitDecode SC = some sc) (hk : bitDecode k = some ks) :
    keyEqRaw (delimit σR ++ SC) k = keyEq σ sc ks := by
  rw [keyEqRaw, firstFrame_delimit, afterFrame_delimit, keyEq,
    all2_decode hk hSC fun a b x y ha hb => by
      rw [natAt hσ, Option.some.inj ha, Option.some.inj hb]]

/-- One cell `e'` of the Nash check, read on `delimit c ++ u` for the context
`c = delimit σ ++ delimit SC ++ delimit NB ++ T` and the raw utility `u` of the chosen cell. -/
private def nashCellRaw (c e' : List Bool) : Bool :=
  !keyEqRaw (delimit (firstFrame (firstFrame c)) ++
      firstFrame (afterFrame (afterFrame (firstFrame c)))) (afterFrame (firstFrame e')) ||
    !decide (decodeNat (afterFrame c) < decodeNat (afterFrame e'))

/-- The Nash check for one raw cell `e`, read on `c = delimit σ ++ delimit SC ++ delimit NB ++ T`.
-/
private def nashRaw (c e : List Bool) : Bool :=
  keyEqRaw (delimit (firstFrame c) ++ firstFrame (afterFrame c)) (firstFrame e) &&
    allF nashCellRaw (delimit c ++ afterFrame e) (afterFrame (afterFrame (afterFrame c)))

private theorem nashRaw_eq {σR p NB T : List Bool} {σ nb : List ℕ} {tbl : List (List ℕ × ℕ)}
    (hσ : bitDecode σR = some σ) (hNB : bitDecode NB = some nb) (hT : bitDecode T = some tbl) :
    anyF nashRaw (delimit σR ++ (delimit (delimit p ++ NB) ++ (delimit NB ++ T))) T =
      nashOk σ (decodeNat p) nb tbl := by
  rw [nashOk, anyF_decode hT]
  intro e cell he
  obtain ⟨hk, hu⟩ := decode_pair_fields he
  simp only [nashRaw, firstFrame_delimit, afterFrame_delimit,
    keyEqRaw_eq hσ (decode_cons hNB) hk]
  congr 1
  rw [allF_decode hT]
  intro e' cell' he'
  obtain ⟨hk', hu'⟩ := decode_pair_fields he'
  simp only [nashCellRaw, firstFrame_delimit, afterFrame_delimit,
    keyEqRaw_eq hσ hNB (decode_afterFrame hk'), Option.some.inj hu, Option.some.inj hu']
  rw [show (!decide (cell.2 < cell'.2)) = decide (cell'.2 ≤ cell.2) by
    rw [Bool.eq_iff_iff]; simp]

/-- A neighbour `q` of a player, read on `delimit X ++ p` for the raw instance `X` and the raw
player `p`. -/
private def neighbourRaw (c q : List Bool) : Bool :=
  frameLt q (firstFrame c) && !decide (decodeNat q = decodeNat (afterFrame c))

/-- A key of a raw cell `e`, read on `delimit X ++ SC`. -/
private def cellKeyRaw (c e : List Bool) : Bool := keyOkRaw c (firstFrame e)

/-- The check of the raw player `p` of the raw instance `X`, for the raw actions `σR`, bound `MR`
and list `UR`. -/
private def playerOkRaw (X σR MR UR p : List Bool) : Bool :=
  !(actR X p).isEmpty && !decide (decodeNat MR < decodeNat (actR X p)) &&
    allF neighbourRaw (delimit X ++ p) (nbR X p) &&
    !frameLt (encodeNat 3) (nbR X p) &&
    FrameCount.countCheck false (normNats (nbR X p)) [true, true] &&
    allF cellKeyRaw (delimit X ++ (delimit p ++ nbR X p)) (tblR X p) &&
    FrameCount.countCheck false (normKeys (tblR X p)) [true, true] && !(tblR X p).isEmpty &&
    ([0, 1, 2, 3].all fun j => allF (closedRaw j)
      (delimit X ++ (delimit UR ++ (delimit (delimit p ++ nbR X p) ++ tblR X p))) (tblR X p)) &&
    decide (decodeNat (frameAt p σR) < decodeNat (actR X p)) &&
    anyF nashRaw (delimit σR ++ (delimit (delimit p ++ nbR X p) ++ (delimit (nbR X p) ++
      tblR X p))) (tblR X p)

private theorem playerOkRaw_eq {X σR MR UR p : List Bool} {i : PureNashGraphicalGamesInstance}
    {σ U : List ℕ} (hX : bitDecode X = some i) (hσ : bitDecode σR = some σ)
    (hU : bitDecode UR = some U) :
    playerOkRaw X σR MR UR p = playerOk i σ (decodeNat MR) U (decodeNat p) := by
  obtain ⟨hA, hNB, hT⟩ := player_raw hX p
  have hSC := decode_cons (a := p) hNB
  have hA0 : (actR X p).isEmpty = decide (numActions i (decodeNat p) = 0) := by
    rw [← hA, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, decodeNat_eq_zero_iff]
  simp only [playerOkRaw, playerOk, hA0, hA, natAt hσ, countCheck_nats hNB, countCheck_keys hT,
    isEmpty_of_decode hT, frameLt_decode hNB, decode_encodeNat]
  rw [allF_decode hNB (Q := fun q => decide (q < i.length) && decide (q ≠ decodeNat p))
      fun q n hq => by
        simp only [neighbourRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hX,
          Option.some.inj hq, ne_eq, decide_not],
    allF_decode hT (Q := fun e => keyOk i (scope i (decodeNat p)) e.1) fun e cell he => by
        rw [cellKeyRaw, keyOkRaw_eq hX hSC (decode_pair_fields he).1]; rfl,
    nashRaw_eq hσ hNB hT]
  have hcl : ∀ j, allF (closedRaw j)
      (delimit X ++ (delimit UR ++ (delimit (delimit p ++ nbR X p) ++ tblR X p))) (tblR X p) =
        closedOk i U (scope i (decodeNat p)) (table i (decodeNat p)) j := fun j =>
    closedRaw_eq j hX hU hSC hT
  simp only [hcl, ne_eq, decide_not, ← Nat.not_lt]

/-- A raw entry `e` of the list `U` below the raw bound `M`. -/
private def belowRaw (M e : List Bool) : Bool := decide (decodeNat e < decodeNat M)

/-- The check of the raw player `p`, read on `delimit X ++ delimit σ ++ delimit M ++ U`; an
entry of `U` that is not a player passes. -/
private def playerRaw (c p : List Bool) : Bool :=
  !frameLt p (firstFrame c) ||
    playerOkRaw (firstFrame c) (firstFrame (afterFrame c)) (firstFrame (afterFrame (afterFrame c)))
      (afterFrame (afterFrame (afterFrame c))) p

/-- The check on a raw instance `x` and a raw certificate `w = delimit σ ++ delimit M ++ U`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !x.isEmpty && !frameLt (firstFrame (afterFrame w)) x &&
    FrameCount.countCheck false (normNats (afterFrame (afterFrame w))) [true, true] &&
    allF belowRaw (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    frameCountEq (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    allF playerRaw (delimit x ++ (delimit (firstFrame w) ++ (delimit (firstFrame (afterFrame w)) ++
      afterFrame (afterFrame w)))) (afterFrame (afterFrame w))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PureNashGraphicalGamesInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PureNashGraphicalGamesInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨σ, M, U⟩ := c
  obtain ⟨hσ, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hM, hU⟩ := decode_pair_fields hw₁
  have eM : decodeNat (firstFrame (afterFrame w)) = M := Option.some.inj hM
  simp only [checkRaw, check, isEmpty_of_decode hx, frameLt_decode hx, eM, countCheck_nats hU,
    frameCountEq_decode hU]
  rw [allF_decode hU (Q := fun e => decide (e < M)) fun e n he => by
      rw [belowRaw, Option.some.inj he, eM],
    allF_decode hU (Q := fun p => !decide (p < i.length) || playerOk i σ M U p) fun p n hp => by
      rw [playerRaw, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit,
        afterFrame_delimit, firstFrame_delimit, afterFrame_delimit, frameLt_decode hx,
        playerOkRaw_eq hx hσ hU, eM, Option.some.inj hp]]

private theorem verify_of_decode {x w : List Bool} {i : PureNashGraphicalGamesInstance}
    {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := PureNashGraphicalGamesInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyBool (b : Bool) : IsPolyTime fun _ : List Bool => b := by
  have ht : IsPolyTime fun _ : List Bool => true := by
    convert (polyConst []).comp polyIsEmpty using 1
    rfl
  cases b
  · simpa using polyNotB ht
  · exact ht

private theorem polyListAll (g : ℕ → List Bool → Bool) :
    ∀ ms : List ℕ, (∀ m ∈ ms, IsPolyTime (g m)) → IsPolyTime fun s => ms.all fun m => g m s
  | [], _ => by simpa using polyBool true
  | m :: ms, h => by
    simp only [List.all_cons]
    exact combine Bool.and (h m (by simp)) (polyListAll g ms fun m' hm' => h m' (by simp [hm']))

private theorem polyCountTwo {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => FrameCount.countCheck false (f s) [true, true] :=
  (polyPair hf (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)

private theorem polyNormNats : IsPolyTime normNats := polyFrameMap _ _ _

private theorem polyNormKeys : IsPolyTime normKeys :=
  (polyFrameMap firstStep firstFinish (false, false)).comp (polyFrameMap _ _ _)

section Poly

variable {X q : List Bool → List Bool}

private theorem polyActR (hX : IsPolyTime X) (hq : IsPolyTime q) :
    IsPolyTime fun s => actR (X s) (q s) :=
  (polyFrameAt hq hX).comp polyFirstFrame

private theorem polyNbR (hX : IsPolyTime X) (hq : IsPolyTime q) :
    IsPolyTime fun s => nbR (X s) (q s) :=
  ((polyFrameAt hq hX).comp polyAfterFrame).comp polyFirstFrame

private theorem polyTblR (hX : IsPolyTime X) (hq : IsPolyTime q) :
    IsPolyTime fun s => tblR (X s) (q s) :=
  ((polyFrameAt hq hX).comp polyAfterFrame).comp polyAfterFrame

end Poly

private theorem polyKeyOkRaw {c k : List Bool → List Bool} (hc : IsPolyTime c) (hk : IsPolyTime k) :
    IsPolyTime fun s => keyOkRaw (c s) (k s) :=
  polyAll2 (polyNatLt (polyAfterFrame.comp polyFirstFrame)
    (polyActR polyFirstFrame (polyAfterFrame.comp polyAfterFrame))) (hc.comp polyFirstFrame) hk
    (hc.comp polyAfterFrame)

private theorem polySetOkRaw (j : ℕ) :
    IsPolyTime fun s => setOkRaw j (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  refine combine Bool.and (combine Bool.and ?_ ?_) ?_
  · exact polyAll2 (P := fun _ _ _ => true) (polyBool true) (polyConst []) (hA.comp hF)
      (hF.comp hF)
  · exact polyNatEq (polyFrameAt (polyConst _) (hA.comp hF)) (hF.comp hA)
  · refine polyListAll (fun m s => decide (m = j) ||
      decide (decodeNat (frameAt (encodeNat m) (firstFrame (afterFrame s))) =
        decodeNat (frameAt (encodeNat m) (firstFrame (firstFrame s))))) _ fun m _ => ?_
    exact combine Bool.or (polyBool _) (polyNatEq (polyFrameAt (polyConst _) (hA.comp hF))
      (polyFrameAt (polyConst _) (hF.comp hF)))

private theorem polyClosedVRaw (j : ℕ) :
    IsPolyTime fun s => closedVRaw j (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc := hF.comp hF
  refine combine Bool.or (polyNotB (polyNatLt hA (polyActR (hc.comp hF)
    (polyFrameAt (polyConst _) (((hc.comp hA).comp hA).comp hF))))) ?_
  exact polyAnyF (polySetOkRaw j) (polyPack (hF.comp hA) hA) (((hc.comp hA).comp hA).comp hA)

private theorem polyClosedRaw (j : ℕ) :
    IsPolyTime fun s => closedRaw j (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or (polyNotB (polyFrameLt (polyConst _) (hA.comp hF)))
    (polyAllF (polyClosedVRaw j) (polyPack hF (hA.comp hF)) ((hF.comp hA).comp hF))

private theorem polyKeyEqRaw {c k : List Bool → List Bool} (hc : IsPolyTime c) (hk : IsPolyTime k) :
    IsPolyTime fun s => keyEqRaw (c s) (k s) :=
  polyAll2 (polyNatEq (polyAfterFrame.comp polyFirstFrame)
    (polyFrameAt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)) (hc.comp polyFirstFrame) hk
    (hc.comp polyAfterFrame)

private theorem polyNashCellRaw :
    IsPolyTime fun s => nashCellRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc := hF.comp hF
  exact combine Bool.or (polyNotB (polyKeyEqRaw (polyPack (hc.comp hF)
    (((hc.comp hA).comp hA).comp hF)) ((hA.comp hF).comp hA)))
    (polyNotB (polyNatLt (hF.comp hA) (hA.comp hA)))

private theorem polyNashRaw : IsPolyTime fun s => nashRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (polyKeyEqRaw (polyPack (hF.comp hF) ((hF.comp hA).comp hF))
    (hA.comp hF)) (polyAllF polyNashCellRaw (polyPack hF (hA.comp hA))
      (((hF.comp hA).comp hA).comp hA))

private theorem polyNeighbourRaw :
    IsPolyTime fun s => neighbourRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (polyFrameLt hA (hF.comp hF)) (polyNotB (polyNatEq hA (hF.comp hA)))

private theorem polyPlayerOkRaw {X σR MR UR p : List Bool → List Bool} (hX : IsPolyTime X)
    (hσ : IsPolyTime σR) (hM : IsPolyTime MR) (hU : IsPolyTime UR) (hp : IsPolyTime p) :
    IsPolyTime fun s => playerOkRaw (X s) (σR s) (MR s) (UR s) (p s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := polyActR hX hp
  have hn := polyNbR hX hp
  have ht := polyTblR hX hp
  have hsc := polyPack hp hn
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNotB (ha.comp polyIsEmpty)) (polyNotB (polyNatLt hM ha)))
    (polyAllF polyNeighbourRaw (polyPack hX hp) hn))
    (polyNotB (polyFrameLt (polyConst _) hn))) (polyCountTwo (hn.comp polyNormNats)))
    (polyAllF (P := cellKeyRaw) ?_ (polyPack hX hsc) ht)) (polyCountTwo (ht.comp polyNormKeys)))
    (polyNotB (ht.comp polyIsEmpty))) ?_) (polyNatLt (polyFrameAt hp hσ) ha))
    (polyAnyF polyNashRaw (polyPack hσ (polyPack hsc (polyPack hn ht))) ht)
  · exact polyKeyOkRaw hF (hA.comp hF)
  · exact polyListAll (fun j s => allF (closedRaw j)
      (delimit (X s) ++ (delimit (UR s) ++ (delimit (delimit (p s) ++ nbR (X s) (p s)) ++
        tblR (X s) (p s)))) (tblR (X s) (p s))) _ fun j _ =>
      polyAllF (polyClosedRaw j) (polyPack hX (polyPack hU (polyPack hsc ht))) ht

private theorem polyPlayerRaw : IsPolyTime fun s => playerRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or (polyNotB (polyFrameLt hA (hF.comp hF)))
    (polyPlayerOkRaw (hF.comp hF) ((hF.comp hA).comp hF) (((hF.comp hA).comp hA).comp hF)
      (((hF.comp hA).comp hA).comp hA) hA)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hσ := hW.comp hF
  have hM := (hW.comp hA).comp hF
  have hU := (hW.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (hX.comp polyIsEmpty)) (polyNotB (polyFrameLt hM hX)))
    (polyCountTwo (hU.comp polyNormNats)))
    (polyAllF (P := belowRaw) (polyNatLt hA hF) hM hU)) (polyFrameCountEq hM hU))
    (polyAllF polyPlayerRaw (polyPack hX (polyPack hσ (polyPack hM hU))) hU)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable PureNashGraphicalGamesInstance :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        polyDecodable_nat))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.2 n.lt_two_pow_self

private theorem length_encode_nats_le (ns : List ℕ) (B : ℕ) (h : ∀ v ∈ ns, v ≤ B) :
    (bitEncode ns).length ≤ ns.length * (2 * B + 1) := by
  induction ns with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons v ns ih =>
    have hv := h v (by simp)
    have hns := ih fun u hu => h u (by simp [hu])
    change (delimit (bitEncode v) ++ bitEncode ns).length ≤ _
    have hs : (bitEncode v).length ≤ B :=
      (BinaryNatEncoding.length_encodeNat v).trans_le ((size_le_self v).trans hv)
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

-- Each player's number of actions is at most the number of cells of its table.
private theorem numActions_le_length_table {i : PureNashGraphicalGamesInstance} (hw : WellFormed i)
    {p : ℕ} (hp : p < i.length) : numActions i p ≤ (table i p).length := by
  obtain ⟨-, hwf⟩ := hw
  obtain ⟨-, -, hnb, -, hperm⟩ := hwf p hp
  rw [← List.length_map, hperm.length_eq]
  have hsub : ((List.range (numActions i p)).map fun t => t :: (neighbours i p).map fun _ => 0) ⊆
      combinedStrategies i p := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk
    rw [combinedStrategies, List.mem_sections, scope, List.map_cons]
    refine List.Forall₂.cons ht ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro q hq
    exact List.mem_range.2 ((hwf q (hnb q hq).1).1)
  have hnd : ((List.range (numActions i p)).map fun t =>
      t :: (neighbours i p).map fun _ => 0).Nodup :=
    List.nodup_range.map fun a b h => (List.cons.inj h).1
  simpa using (hnd.subperm hsub).length_le

-- The number of players and the numbers of actions add up to at most the length of the input.
private theorem bound_le_length {x : List Bool} {i : PureNashGraphicalGamesInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) :
    i.length + (i.map Prod.fst).sum ≤ x.length := by
  have hs := sum_le_of_decode (fun pl : ℕ × List ℕ × List (List ℕ × ℕ) => pl.2.2.length + 1)
    (fun b pl hb => by
      obtain ⟨a, nb, tbl⟩ := pl
      obtain ⟨ap, r, rfl, -, hr⟩ := decoded_pair_parts hb
      have := decoded_snd_list_length_le hr
      simp only [List.length_append, length_delimit]
      omega) hx
  have hle : (i.map Prod.fst).sum ≤ (i.map fun pl => pl.2.2.length).sum := by
    refine List.sum_le_sum fun pl hpl => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hpl
    have := numActions_le_length_table hw hj
    rwa [numActions, table, List.getD_eq_getElem _ _ hj] at this
  have hsum : (i.map fun pl : ℕ × List ℕ × List (List ℕ × ℕ) => pl.2.2.length + 1).sum =
      (i.map fun pl => pl.2.2.length).sum + i.length := by
    rw [List.sum_map_add]
    simp
  omega

/-- **The certificate is short.** The certificate of a pure Nash equilibrium of a well-formed
instance is at most `7 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificate_le {x : List Bool} {i : PureNashGraphicalGamesInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (σ : ∀ p : Fin i.length, Fin (numActions i p)) :
    (bitEncode ((List.ofFn fun p => (σ p : ℕ), i.length + (i.map Prod.fst).sum,
      List.range (i.length + (i.map Prod.fst).sum)) : Certificate)).length ≤
        7 * (x.length + 1) ^ 2 := by
  set M := i.length + (i.map Prod.fst).sum with hM
  have hML : M ≤ x.length := bound_le_length hx hw
  have haM : ∀ p < i.length, numActions i p ≤ M := by
    intro p hp
    have : numActions i p ∈ i.map Prod.fst := by
      rw [numActions, List.getD_eq_getElem _ _ hp]
      exact List.mem_map_of_mem (List.getElem_mem hp)
    have := List.le_sum_of_mem this
    omega
  have hσ := length_encode_nats_le (List.ofFn fun p => (σ p : ℕ)) M (by
    intro v hv
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hv
    exact ((σ p).2.trans_le (haM p p.2)).le)
  have hU := length_encode_nats_le (List.range M) M fun v hv => (List.mem_range.1 hv).le
  have hMs : (bitEncode M).length ≤ M :=
    (BinaryNatEncoding.length_encodeNat M).trans_le (size_le_self M)
  change (delimit (bitEncode (List.ofFn fun p => (σ p : ℕ))) ++
    (delimit (bitEncode M) ++ bitEncode (List.range M))).length ≤ _
  simp only [List.length_append, length_delimit, List.length_ofFn, List.length_range] at hσ hU ⊢
  have h1 : i.length * (2 * M + 1) ≤ x.length * (2 * x.length + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * (2 * M + 1) ≤ x.length * (2 * x.length + 1) := Nat.mul_le_mul hML (by omega)
  nlinarith

/-- **PURE NASH EQUILIBRIUM in graphical games (3-bounded neighbourhood) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem pureNashGraphicalGames_mem_NP :
    pureNashGraphicalGamesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 7 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PureNashGraphicalGamesInstance) x with
  | none =>
    simp [pureNashGraphicalGamesDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [pureNashGraphicalGamesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, h, σ, hσ⟩
      refine ⟨bitEncode ((List.ofFn fun p => (σ p : ℕ), i.length + (i.map Prod.fst).sum,
        List.range (i.length + (i.map Prod.fst).sum)) : Certificate), ?_, ?_⟩
      · simpa using length_certificate_le hx hw σ
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hσ
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PureNashGraphicalGames
