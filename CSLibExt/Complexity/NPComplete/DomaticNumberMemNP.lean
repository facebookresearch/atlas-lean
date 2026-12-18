/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DomaticNumberDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# DOMATIC NUMBER belongs to NP

For a well-formed instance `(n, E, K)`, the domatic number is at least `K ≥ 1` exactly when some
map `c : Fin n → Fin K` has every block `c⁻¹(j)` dominating: merging the blocks `c⁻¹(j)` with
`j ≥ K - 1` into one keeps every block dominating (`feasible_iff`). Every well-formed instance with
`K = 1` is a yes-instance. With `K ≥ 2` every vertex has a neighbour, so `n ≤ 2 |E|`
(`exists_adj_of_two_le`, `le_two_mul_length`), and a certificate `(R, C, D)` can list the vertices:

* the labels `R = (0, …, n - 1)`, checked as `n` increasing numbers below `n`; they stand for the
  vertices and the colors, which the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` do not index;
* the colors `C = (c₀, …, c_{n-1})`, each below `K`;
* for each vertex `v`, a list `D_v` of `n` vertices whose `j`-th entry, for `j < K`, has color `j`
  and is `v` or a neighbour of `v`.

`check_sound` and `exists_check` relate the check on decoded data to maps with dominating blocks;
the certificate of `exists_check` has at most `4 (n + 1)³` bits (`length_encode_le`).

The verifier `verify` reads the witness as one frame followed by the certificate. The frame is a
certificate of the GRAPH COLORING verifier `GraphColoring.Verification.gcCheck` for the instance
`(n, E, n)` (`gcInstanceOf`). GRAPH COLORING accepts that instance exactly when its edge list is
well formed, because every graph on `n` vertices is `n`-colorable
(`graphColoringDec_iff_wellFormed`): the frame certifies that `E` has no repeated entry, no loop,
no reversed pair and no endpoint outside `{0, …, n - 1}`. The verifier then checks that the rest
decodes, that `0 < K ≤ n`, and that `K = 1` or the certificate passes, read on the raw input with
the polynomial-time loops over frames (`checkRaw`, `checkRaw_eq`, `polyCheckRaw`). A witness of at
most `200 (|x| + 1)³` bits suffices for every yes-instance `x`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DomaticNumber

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Exactly `K` dominating blocks -/

-- Merging the blocks `c⁻¹(j)` with `j ≥ K - 1` into one keeps every block dominating, so for
-- `K ≥ 1` the domatic number is at least `K` exactly when some map into `Fin K` has dominating
-- blocks.
private theorem feasible_iff {i : DomaticNumberInstance} (hK : 0 < i.2.2) :
    DomaticNumberFeasible i ↔
      ∃ c : Fin i.1 → Fin i.2.2, ∀ j, (Graph i).IsDominating {v | c v = j} := by
  constructor
  · rintro ⟨k, hk, c, hc⟩
    refine ⟨fun v => ⟨min (c v) (i.2.2 - 1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩,
      fun j v => ?_⟩
    have hj : (j : ℕ) < k := lt_of_lt_of_le j.isLt hk
    have hmin : ∀ u, c u = ⟨j, hj⟩ →
        (⟨min (c u) (i.2.2 - 1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩ : Fin i.2.2) =
          j := by
      intro u hu
      ext
      simp only [hu]
      exact Nat.min_eq_left (by have := j.isLt; omega)
    rcases hc ⟨j, hj⟩ v with h | ⟨u, hu, hadj⟩
    · exact Or.inl (hmin v h)
    · exact Or.inr ⟨u, hmin u hu, hadj⟩
  · rintro ⟨c, hc⟩
    exact ⟨i.2.2, le_rfl, c, hc⟩

-- With at least two dominating blocks every vertex has a neighbour: a block that misses the
-- vertex contains one.
private theorem exists_adj_of_two_le {n K : ℕ} {G : SimpleGraph (Fin n)} (hK : 2 ≤ K)
    {c : Fin n → Fin K} (hc : ∀ j, G.IsDominating {v | c v = j}) (v : Fin n) :
    ∃ u, G.Adj u v := by
  have hj : ∃ j : Fin K, c v ≠ j := by
    by_cases h : (c v : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun he => by simp [he] at h⟩
    · exact ⟨⟨0, by omega⟩, fun he => h (by rw [he])⟩
  obtain ⟨j, hj⟩ := hj
  rcases hc j v with h | ⟨u, -, hadj⟩
  · exact absurd h hj
  · exact ⟨u, hadj⟩

-- When every vertex has a neighbour, every vertex is an endpoint of a listed edge.
private theorem le_two_mul_length {n : ℕ} {E : List (ℕ × ℕ)}
    (h : ∀ v, ∃ u, (Cslib.Complexity.Karp.edgeGraph n E).Adj u v) : n ≤ 2 * E.length := by
  classical
  have hsub : Finset.range n ⊆ (E.flatMap fun e => [e.1, e.2]).toFinset := by
    intro v hv
    obtain ⟨u, hu⟩ := h ⟨v, Finset.mem_range.mp hv⟩
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hu
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rcases hu.2 with he | he
    · exact ⟨_, he, Or.inr rfl⟩
    · exact ⟨_, he, Or.inl rfl⟩
  have hlen : ∀ L : List (ℕ × ℕ), (L.flatMap fun e => [e.1, e.2]).length = 2 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  calc n = (Finset.range n).card := (Finset.card_range n).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (E.flatMap fun e => [e.1, e.2]).length := List.toFinset_card_le _
    _ = 2 * E.length := hlen E

/-! ### The check on decoded instances -/

/-- The certificate `(R, C, D)` for an instance `(n, E, K)` with `K ≥ 2`: the labels
`R = (0, …, n - 1)` of the vertices and of the colors, the colors `C = (c₀, …, c_{n-1})` of the
vertices, and for each vertex `v` the list `D_v` (the `v`-th entry of `D`) whose `j`-th entry, for
`j < K`, is a vertex of color `j` that is `v` or a neighbour of `v`. -/
private abbrev Certificate := List ℕ × List ℕ × List (List ℕ)

/-- `(u, v)` or `(v, u)` is listed in `E`. -/
private def listed (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => decide (e.1 = u) && decide (e.2 = v) || decide (e.1 = v) && decide (e.2 = u)

/-- The entry `u` for the color `j` of the vertex `v`: for `j < K`, `u` is a vertex of color `j`
equal or adjacent to `v`. -/
private def entryOk (E : List (ℕ × ℕ)) (C : List ℕ) (K v j u : ℕ) : Bool :=
  !decide (j < K) ||
    decide (u < C.length) && decide (C.getD u 0 = j) && (decide (u = v) || listed E u v)

/-- The entries `D_v` of the vertex `v`, one for each color label of `R`. -/
private def vertexOk (E : List (ℕ × ℕ)) (C R : List ℕ) (K v : ℕ) (Dv : List ℕ) : Bool :=
  decide (R.length = Dv.length) && (R.zip Dv).all fun p => entryOk E C K v p.1 p.2

/-- The labels `R` are `n` increasing numbers below `n`. -/
private def labelsOk (n : ℕ) (R : List ℕ) : Bool :=
  decide (R.length = n) &&
    (decide (R.length = (R.tail ++ [n]).length) &&
      (R.zip (R.tail ++ [n])).all fun p => decide (p.1 < p.2))

/-- The check of a certificate against a decoded instance with `K ≥ 2`. -/
private def check (i : DomaticNumberInstance) (w : Certificate) : Bool :=
  labelsOk i.1 w.1 && decide (w.2.1.length = i.1) && w.2.1.all (fun c => decide (c < i.2.2)) &&
    (decide (w.1.length = w.2.2.length) &&
      (w.1.zip w.2.2).all fun p => vertexOk i.2.1 w.2.1 w.1 i.2.2 p.1 p.2)

-- A list whose entries, each followed by the next one and the last by `m`, increase.
private theorem pairwise_append_of_shift : ∀ (R : List ℕ) (m : ℕ), R ≠ [] →
    (R.zip (R.tail ++ [m])).all (fun p => decide (p.1 < p.2)) = true →
      (R ++ [m]).Pairwise (· < ·)
  | [], _, h, _ => absurd rfl h
  | [a], m, _, h => by simpa using h
  | a :: b :: R, m, _, h => by
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_append_of_shift (b :: R) m (List.cons_ne_nil _ _) (by simpa using h.2)
    rw [List.cons_append] at ih
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

-- Labels that pass `labelsOk n` include every number below `n`.
private theorem mem_of_labelsOk {n : ℕ} {R : List ℕ} (h : labelsOk n R = true) {v : ℕ}
    (hv : v < n) : v ∈ R := by
  classical
  simp only [labelsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlen, -, hz⟩ := h
  have hne : R ≠ [] := by
    rintro rfl
    simp only [List.length_nil] at hlen
    omega
  obtain ⟨hR, -, hlt⟩ := List.pairwise_append.mp (pairwise_append_of_shift R n hne hz)
  have hsub : R.toFinset ⊆ Finset.range n := fun r hr =>
    Finset.mem_range.mpr (hlt r (List.mem_toFinset.mp hr) n (List.mem_singleton_self n))
  have hcard : R.toFinset.card = n := by
    rw [List.toFinset_card_of_nodup (hR.imp ne_of_lt), hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hv)

/-- **Soundness.** A passing certificate gives a map into `Fin K` with dominating blocks. -/
private theorem check_sound {i : DomaticNumberInstance} {w : Certificate} (hKn : i.2.2 ≤ i.1)
    (h : check i w = true) :
    ∃ c : Fin i.1 → Fin i.2.2, ∀ j, (Graph i).IsDominating {v | c v = j} := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨R, C, D⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hR, hC⟩, hCK⟩, hRD, hD⟩ := h
  dsimp only at hKn hR hC hCK hRD hD ⊢
  have hcol (v : Fin n) : C.getD v 0 < K := by
    rw [List.getD_eq_getElem _ _ (hC ▸ v.isLt)]
    exact hCK _ (List.getElem_mem _)
  refine ⟨fun v => ⟨C.getD v 0, hcol v⟩, fun j v => ?_⟩
  obtain ⟨a, ha, hav⟩ := List.mem_iff_getElem.mp (mem_of_labelsOk hR v.isLt)
  have hDa : vertexOk E C R K v (D[a]'(hRD ▸ ha)) = true := by
    have hm := List.getElem_mem (l := R.zip D) (n := a)
      (by simp only [List.length_zip, lt_min_iff]; exact ⟨ha, hRD ▸ ha⟩)
    rw [List.getElem_zip] at hm
    simpa [hav] using hD _ hm
  simp only [vertexOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hDa
  obtain ⟨hlen, hent⟩ := hDa
  obtain ⟨b, hb, hbj⟩ := List.mem_iff_getElem.mp
    (mem_of_labelsOk hR (lt_of_lt_of_le j.isLt hKn))
  have hu : entryOk E C K v j ((D[a]'(hRD ▸ ha))[b]'(hlen ▸ hb)) = true := by
    have hm := List.getElem_mem (l := R.zip (D[a]'(hRD ▸ ha))) (n := b)
      (by simp only [List.length_zip, lt_min_iff]; exact ⟨hb, hlen ▸ hb⟩)
    rw [List.getElem_zip] at hm
    simpa [hbj] using hent _ hm
  generalize (D[a]'(hRD ▸ ha))[b]'(hlen ▸ hb) = u at hu
  simp only [entryOk, j.isLt, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true] at hu
  obtain ⟨⟨hun, hcu⟩, hadj⟩ := hu
  rw [hC] at hun
  by_cases huv : u = v
  · left
    subst huv
    exact Fin.ext hcu
  · right
    refine ⟨⟨u, hun⟩, Fin.ext hcu, ?_⟩
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun he => huv (congrArg Fin.val he), ?_⟩
    simp only [huv, false_or, listed, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hadj
    obtain ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hadj
    · left
      simpa [← h₁, ← h₂] using he
    · right
      simpa [← h₁, ← h₂] using he

/-- **Completeness.** A map into `Fin K` with dominating blocks gives a passing certificate, with
`R = (0, …, n - 1)`, colors below `K`, and `n` lists of `n` vertices. -/
private theorem exists_check {i : DomaticNumberInstance} (hn : 0 < i.1)
    {c : Fin i.1 → Fin i.2.2} (hc : ∀ j, (Graph i).IsDominating {v | c v = j}) :
    ∃ w : Certificate, check i w = true ∧ w.1 = List.range i.1 ∧ w.2.1.length = i.1 ∧
      (∀ x ∈ w.2.1, x < i.2.2) ∧ w.2.2.length = i.1 ∧
        ∀ l ∈ w.2.2, l.length = i.1 ∧ ∀ u ∈ l, u < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  dsimp only at hn c hc ⊢
  have key (v : Fin n) (j : Fin K) :
      ∃ u : Fin n, c u = j ∧ (u = v ∨ (Graph (n, E, K)).Adj u v) := by
    rcases hc j v with h | ⟨u, hu, hadj⟩
    · exact ⟨v, h, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr hadj⟩
  choose f hf using key
  let col : ℕ → ℕ := fun v => if h : v < n then (c ⟨v, h⟩ : ℕ) else 0
  let dom : ℕ → ℕ → ℕ := fun v j => if h : v < n ∧ j < K then (f ⟨v, h.1⟩ ⟨j, h.2⟩ : ℕ) else 0
  have hdom (v j : ℕ) : dom v j < n := by
    simp only [dom]
    split_ifs with h
    · exact (f _ _).isLt
    · exact hn
  have hshift : (List.range n).tail ++ [n] = (List.range n).map Nat.succ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    conv_lhs => rw [List.range_succ_eq_map, List.tail_cons]
    rw [List.range_succ, List.map_append, List.map_singleton]
  have hzip : ∀ {β : Type} (g : ℕ → β),
      (List.range n).zip ((List.range n).map g) = (List.range n).map fun a => (a, g a) := by
    intro β g
    simpa using List.zip_map' (f := id) (g := g) (l := List.range n)
  have hlab : labelsOk n (List.range n) = true := by
    simp only [labelsOk, hshift, hzip, List.length_range, List.length_map, List.all_map,
      decide_true, Bool.true_and, List.all_eq_true, Function.comp_apply, decide_eq_true_eq]
    intro a _
    exact Nat.lt_succ_self a
  have hcolK : ((List.range n).map col).all (fun x => decide (x < K)) = true := by
    simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
      decide_eq_true_eq]
    intro v hv
    simp only [col, hv, ↓reduceDIte]
    exact (c ⟨v, hv⟩).isLt
  have hent (v : ℕ) (hv : v < n) (j : ℕ) :
      entryOk E ((List.range n).map col) K v j (dom v j) = true := by
    by_cases hj : j < K
    · obtain ⟨h₁, h₂⟩ := hf ⟨v, hv⟩ ⟨j, hj⟩
      have hd : dom v j = f ⟨v, hv⟩ ⟨j, hj⟩ := by simp only [dom, hv, hj, and_self, ↓reduceDIte]
      have hu := (f ⟨v, hv⟩ ⟨j, hj⟩).isLt
      have hget : ((List.range n).map col).getD (f ⟨v, hv⟩ ⟨j, hj⟩) 0 = j := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
        simp only [col, hu, ↓reduceDIte, Fin.eta, h₁]
      simp only [entryOk, hd, hget, hj, List.length_map, List.length_range, hu, decide_true,
        Bool.not_true, Bool.false_or, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      rcases h₂ with h₂ | h₂
      · left
        rw [h₂]
      · right
        rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h₂
        simp only [listed, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        rcases h₂.2 with he | he
        · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩
    · simp [entryOk, hj]
  have hvert (v : ℕ) (hv : v < n) : vertexOk E ((List.range n).map col) (List.range n) K v
      ((List.range n).map (dom v)) = true := by
    simp only [vertexOk, hzip, List.length_range, List.length_map, decide_true, Bool.true_and,
      List.all_map, List.all_eq_true, Function.comp_apply]
    intro j _
    exact hent v hv j
  have hall : ((List.range n).zip ((List.range n).map fun v => (List.range n).map (dom v))).all
      (fun p => vertexOk E ((List.range n).map col) (List.range n) K p.1 p.2) = true := by
    rw [hzip]
    simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply]
    exact fun v hv => hvert v hv
  refine ⟨(List.range n, (List.range n).map col,
    (List.range n).map fun v => (List.range n).map (dom v)), ?_, rfl, by simp, ?_, by simp, ?_⟩
  · simp only [check, hlab, hcolK, hall, List.length_map, List.length_range, decide_true,
      Bool.and_true]
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have hv' := List.mem_range.mp hv
    simp only [col, hv', ↓reduceDIte]
    exact (c ⟨v, hv'⟩).isLt
  · intro l hl
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
    refine ⟨by simp, fun u hu => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
    exact hdom v j

/-! ### The check on raw bit strings -/

/-- `(u, v)` or `(v, u)` is the pair `e`, read on `delimit u ++ v`. -/
private def listedRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c)) ||
    decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c))

/-- The entry `u` for the color label `j`, read on
`delimit (delimit v ++ (delimit E ++ (delimit C ++ (delimit K ++ R)))) ++ (delimit j ++ u)`. -/
private def entryRaw (c j u : List Bool) : Bool :=
  !decide (decodeNat j < decodeNat (firstFrame (afterFrame (afterFrame (afterFrame c))))) ||
    frameLt u (firstFrame (afterFrame (afterFrame c))) &&
      decide (decodeNat (frameAt u (firstFrame (afterFrame (afterFrame c)))) = decodeNat j) &&
      (decide (decodeNat u = decodeNat (firstFrame c)) ||
        anyF listedRaw (delimit u ++ firstFrame c) (firstFrame (afterFrame c)))

/-- The entries `Dv` of the vertex `v`, read on
`delimit (delimit E ++ (delimit C ++ (delimit K ++ R))) ++ (delimit v ++ Dv)`. -/
private def vertexRaw (c v Dv : List Bool) : Bool :=
  all2 entryRaw (delimit v ++ c) (afterFrame (afterFrame (afterFrame c))) Dv

/-- The labels `R`, read against the vertex count `N`: each label is below the next one, and the
last one below `N`. -/
private def labelsRaw (N R : List Bool) : Bool :=
  frameCountEq N R &&
    all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] R (afterFrame R ++ delimit N)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  labelsRaw (firstFrame x) (firstFrame w) &&
    frameCountEq (firstFrame x) (firstFrame (afterFrame w)) &&
    allF (fun K c => decide (decodeNat c < decodeNat K)) (afterFrame (afterFrame x))
      (firstFrame (afterFrame w)) &&
    all2 vertexRaw (delimit (firstFrame (afterFrame x)) ++
        (delimit (firstFrame (afterFrame w)) ++ (delimit (afterFrame (afterFrame x)) ++
          firstFrame w)))
      (firstFrame w) (afterFrame (afterFrame w))

-- Dropping the first frame of a list of naturals and appending the frame `N` shifts the list.
private theorem decode_shift {R : List Bool} {rs : List ℕ}
    (h : bitDecode (α := List ℕ) R = some rs) (N : List Bool) :
    bitDecode (α := List ℕ) (afterFrame R ++ delimit N) = some (rs.tail ++ [decodeNat N]) := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have hR := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hafter : afterFrame R ++ delimit N = ((bs.tail ++ [N]).map delimit).flatten := by
    rw [hR]
    cases bs with
    | nil => simp
    | cons b bs => simp
  rw [hafter, undelimitBlocks_flatten_delimit]
  simp [List.map_tail]

private theorem listedRaw_eq (u v : List Bool) {Ew : List Bool} {E : List (ℕ × ℕ)}
    (hE : bitDecode Ew = some E) :
    anyF listedRaw (delimit u ++ v) Ew = listed E (decodeNat u) (decodeNat v) := by
  rw [listed, anyF_decode hE]
  intro e p he
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  have e₁ : decodeNat (firstFrame e) = p.1 := Option.some.inj h₁
  have e₂ : decodeNat (afterFrame e) = p.2 := Option.some.inj h₂
  simp only [listedRaw, firstFrame_delimit, afterFrame_delimit, e₁, e₂]

private theorem entryRaw_eq (v Ew Cw Kw R j u : List Bool) {E : List (ℕ × ℕ)} {C : List ℕ}
    (hE : bitDecode Ew = some E) (hC : bitDecode Cw = some C) :
    entryRaw (delimit v ++ (delimit Ew ++ (delimit Cw ++ (delimit Kw ++ R)))) j u =
      entryOk E C (decodeNat Kw) (decodeNat v) (decodeNat j) (decodeNat u) := by
  simp only [entryRaw, entryOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hC,
    listedRaw_eq u v hE]
  by_cases hu : decodeNat u < C.length
  · have e : decodeNat (frameAt u Cw) = C[decodeNat u] := Option.some.inj (frameAt_decode hC hu)
    rw [List.getD_eq_getElem _ _ hu, e]
  · simp [hu]

private theorem vertexRaw_eq (Ew Cw Kw Rw v Dv : List Bool) {E : List (ℕ × ℕ)} {C R D : List ℕ}
    (hE : bitDecode Ew = some E) (hC : bitDecode Cw = some C) (hR : bitDecode Rw = some R)
    (hD : bitDecode Dv = some D) :
    vertexRaw (delimit Ew ++ (delimit Cw ++ (delimit Kw ++ Rw))) v Dv =
      vertexOk E C R (decodeNat Kw) (decodeNat v) D := by
  simp only [vertexRaw, vertexOk, afterFrame_delimit]
  refine all2_decode (Q := fun j u => entryOk E C (decodeNat Kw) (decodeNat v) j u) hR hD
    fun j u a b hj hu => ?_
  have ea : decodeNat j = a := Option.some.inj hj
  have eb : decodeNat u = b := Option.some.inj hu
  rw [entryRaw_eq v Ew Cw Kw Rw j u hE hC, ea, eb]

private theorem labelsRaw_eq (N R : List Bool) {rs : List ℕ} (h : bitDecode R = some rs) :
    labelsRaw N R = labelsOk (decodeNat N) rs := by
  simp only [labelsRaw, labelsOk, frameCountEq_decode h]
  congr 1
  refine all2_decode (Q := fun a b => decide (a < b)) h (decode_shift h N) fun a b x y ha hb => ?_
  have ex : decodeNat a = x := Option.some.inj ha
  have ey : decodeNat b = y := Option.some.inj hb
  rw [ex, ey]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DomaticNumberInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨R, C, D⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hR, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hC, hD⟩ := decode_pair_fields hw₁
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  simp only [checkRaw, check, labelsRaw_eq _ _ hR, en, frameCountEq_decode hC]
  rw [allF_decode (Q := fun c => decide (c < K)) hC fun b a hb => by
      rw [ek, (Option.some.inj hb : decodeNat b = a)],
    all2_decode (Q := fun v Dv => vertexOk E C R K v Dv) hR hD fun v Dv a b hv hDv => by
      rw [vertexRaw_eq _ _ _ _ v Dv hE hC hR hDv, ek, (Option.some.inj hv : decodeNat v = a)]]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hListed : IsPolyTime fun s => listedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hj := hA.comp hF
  have hu := hA.comp hA
  have hC := ((hF.comp hA).comp hA).comp hF
  have hEntry : IsPolyTime fun s => entryRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyNatLt hj ((((hF.comp hA).comp hA).comp hA).comp hF)))
      (combine Bool.and (combine Bool.and (polyFrameLt hu hC) (polyNatEq (polyFrameAt hu hC) hj))
        (combine Bool.or (polyNatEq hu (hF.comp hF))
          (polyAnyF hListed (polyPack hu (hF.comp hF)) ((hF.comp hA).comp hF))))
  have hVertex : IsPolyTime fun s => vertexRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hEntry (polyPack hj hF) (((hF.comp hA).comp hA).comp hA) hu
  have hN := hX.comp hF
  have hEw := (hX.comp hA).comp hF
  have hKw := (hX.comp hA).comp hA
  have hRw := hW.comp hF
  have hCw := (hW.comp hA).comp hF
  have hDw := (hW.comp hA).comp hA
  have hLabels := combine Bool.and (polyFrameCountEq hN hRw)
    (polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b)) (polyNatLt hj hu)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
      hRw (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hRw.comp hA)
        (hN.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)))
  have hCount := polyFrameCountEq hN hCw
  have hColors := polyAllF (P := fun K c => decide (decodeNat c < decodeNat K))
    (polyNatLt hA hF) hKw hCw
  have hVertices := polyAll2 hVertex (polyPack hEw (polyPack hCw (polyPack hKw hRw))) hRw hDw
  exact combine Bool.and (combine Bool.and (combine Bool.and hLabels hCount) hColors) hVertices

-- The GRAPH COLORING instance `(n, E, n)` of a DOMATIC NUMBER instance `(n, E, K)`, read on its raw
-- encoding. Other membership proofs that go through the GRAPH COLORING verifier need the same glue;
-- it is kept private here so that it can move to one shared lemma.
private def gcInstanceOf (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

/-- **The verifier.** The instance decodes; the first frame of the witness is a GRAPH COLORING
certificate for `(n, E, n)`, which checks that the edge list is well formed; the rest of the
witness decodes as a certificate; `0 < K ≤ n`; and `K = 1` or the certificate passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DomaticNumberInstance) q.1).isSome &&
    GraphColoring.Verification.gcCheck (gcInstanceOf q.1) (firstFrame q.2) &&
    (bitDecode (α := Certificate) (afterFrame q.2)).isSome &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame q.1))) &&
    !decide (decodeNat (firstFrame q.1) < decodeNat (afterFrame (afterFrame q.1))) &&
    (decide (decodeNat (afterFrame (afterFrame q.1)) = decodeNat [true]) ||
      checkRaw q.1 (afterFrame q.2))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hinst : PolyDecodable DomaticNumberInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
  have hgcInst : IsPolyTime gcInstanceOf := polyPack hF (polyPack (hA.comp hF) hF)
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (hX.comp hgcInst)
    (hW.comp hF)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hK := (hX.comp hA).comp hA
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hinst _ hX) hgc) (hcert _ (hW.comp hA)))
    (polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hK))
    (polyNotB (polyNatLt (hX.comp hF) hK)))
    (combine Bool.or
      (polyNatEq hK (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true]))
      (polyCheckRaw hX (hW.comp hA)))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Membership in NP -/

-- The GRAPH COLORING instance read off an encoding of `(n, E, K)` is `(n, E, n)`.
private theorem decode_gcInstanceOf {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, E, K) : DomaticNumberInstance)) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (gcInstanceOf x) = some (n, E, n) := by
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx₁
  have hpair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {p r : List Bool} {a : α}
      {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
      bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
    change (match undelimit (delimit p ++ r) with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) = _
    rw [undelimit_delimit]
    simp only [hp, hr]
  exact hpair hN (hpair hE hN)

-- GRAPH COLORING accepts a bit string decoding to `(n, E, n)` exactly when the edge list is well
-- formed, since every graph on `n` vertices is `n`-colorable. Other membership proofs that go
-- through the GRAPH COLORING verifier need the same glue; it is kept private here so that it can
-- move to one shared lemma.
private theorem graphColoringDec_iff_wellFormed {y : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    (hy : bitDecode (α := GraphColoring.GraphColoringInstance) y = some (n, E, n)) :
    GraphColoring.graphColoringDec y = true ↔ GraphColoring.WellFormed (n, E, n) := by
  have hc : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible] using
      (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  simp only [GraphColoring.graphColoringDec, hy, decide_eq_true_eq, and_iff_left hc]

-- The certificate of `exists_check` has at most `4 (n + 1)³` bits.
private theorem length_encode_le {w : Certificate} {n K : ℕ} (hKn : K ≤ n)
    (hR : w.1 = List.range n) (hC : w.2.1.length = n) (hCK : ∀ x ∈ w.2.1, x < K)
    (hD : w.2.2.length = n) (hDl : ∀ l ∈ w.2.2, l.length = n ∧ ∀ u ∈ l, u < n) :
    (bitEncode w).length ≤ 4 * (n + 1) ^ 3 := by
  obtain ⟨R, C, D⟩ := w
  dsimp only at hR hC hCK hD hDl
  subst hR
  have h₁ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range n) n (by simp) fun a ha => List.mem_range.mp ha
  have h₂ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le C n hC.le
    fun a ha => lt_of_lt_of_le (hCK a ha) hKn
  generalize hB : n * (2 * n + 1) = B at h₁ h₂
  have h₃ : (bitEncode D).length ≤ D.length * (2 * B + 1) := by
    clear hD
    induction D with
    | nil => exact Nat.zero_le _
    | cons l D ih =>
      have hl := hDl l (by simp)
      have hb := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le l n
        hl.1.le hl.2
      rw [hB] at hb
      have ht := ih fun l' hl' => hDl l' (by simp [hl'])
      change (delimit (bitEncode l) ++ bitEncode D).length ≤ _
      simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
      omega
  change (delimit (bitEncode (List.range n)) ++ (delimit (bitEncode C) ++ bitEncode D)).length ≤ _
  simp only [List.length_append, length_delimit]
  rw [hD] at h₃
  subst hB
  nlinarith

/-- **DOMATIC NUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem domaticNumber_mem_NP :
    domaticNumberDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have d0 : decodeNat [] = 0 := rfl
  have d1 : decodeNat [true] = 1 := rfl
  cases hx : bitDecode (α := DomaticNumberInstance) x with
  | none => simp [domaticNumberDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
    obtain ⟨-, hK⟩ := decode_pair_fields hx₁
    have en : decodeNat (firstFrame x) = n := Option.some.inj hN
    have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
    have hgc := decode_gcInstanceOf hx
    simp only [domaticNumberDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w₁, hw₁, hc₁⟩ := (GraphColoring.Verification.graphColoringDec_iff
        (gcInstanceOf x)).mp ((graphColoringDec_iff_wellFormed hgc).mpr hw.1)
      rw [GraphColoring.Verification.eval_witnessBound] at hw₁
      have hlen : (gcInstanceOf x).length ≤ 2 * x.length := by
        obtain ⟨p, r, hxr, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
        obtain ⟨q, t, hrt, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
        subst hxr hrt
        simp only [gcInstanceOf, firstFrame_delimit, afterFrame_delimit, List.length_append,
          length_delimit]
        omega
      have hcert : ∃ w₂ : List Bool, (bitDecode (α := Certificate) w₂).isSome ∧
          (K = 1 ∨ checkRaw x w₂ = true) ∧ w₂.length ≤ 32 * (x.length + 1) ^ 3 := by
        by_cases hK1 : K = 1
        · refine ⟨bitEncode (([], [], []) : Certificate), by simp [bitDecode_bitEncode],
            Or.inl hK1, ?_⟩
          have : (bitEncode (([], [], []) : Certificate)).length = 2 := rfl
          rw [this]
          nlinarith [Nat.one_le_pow 3 (x.length + 1) (Nat.succ_pos _)]
        · obtain ⟨c, hc⟩ := (feasible_iff hw.2.1).mp hf
          have hK0 : 0 < K := hw.2.1
          have hKn : K ≤ n := hw.2.2
          have hK2 : 2 ≤ K := by omega
          have hnE : n ≤ 2 * E.length := le_two_mul_length (exists_adj_of_two_le hK2 hc)
          have hEx : E.length ≤ x.length :=
            Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
          obtain ⟨w₂, hch, hR, hC, hCK, hD, hDl⟩ := exists_check (by omega) hc
          refine ⟨bitEncode w₂, by simp [bitDecode_bitEncode], Or.inr ?_, ?_⟩
          · rw [checkRaw_eq hx (bitDecode_bitEncode w₂)]
            exact hch
          · have hb := length_encode_le hw.2.2 hR hC hCK hD hDl
            have hn : n + 1 ≤ 2 * (x.length + 1) := by omega
            calc (bitEncode w₂).length ≤ 4 * (n + 1) ^ 3 := hb
              _ ≤ 4 * (2 * (x.length + 1)) ^ 3 := by gcongr
              _ = 32 * (x.length + 1) ^ 3 := by ring
      obtain ⟨w₂, hd₂, hk₂, hl₂⟩ := hcert
      refine ⟨delimit w₁ ++ w₂, ?_, ?_⟩
      · have hL : 1 ≤ x.length + 1 := Nat.succ_pos _
        have h₁ : w₁.length ≤ 60 * (x.length + 1) ^ 2 := by
          calc w₁.length ≤ 15 * ((gcInstanceOf x).length + 1) ^ 2 := hw₁
            _ ≤ 15 * (2 * (x.length + 1)) ^ 2 := by gcongr; omega
            _ = 60 * (x.length + 1) ^ 2 := by ring
        have h₂ : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 :=
          Nat.pow_le_pow_right hL (by norm_num)
        have h₃ : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow _ _ hL
        simp only [List.length_append, length_delimit]
        nlinarith
      · simp only [verify, hx, Option.isSome_some, firstFrame_delimit, afterFrame_delimit, hc₁,
          hd₂, en, ek, d0, d1, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not, not_lt, Bool.or_eq_true]
        exact ⟨⟨hw.2.1, hw.2.2⟩, hk₂⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt, en, ek, d0, d1] at hv
      obtain ⟨⟨⟨⟨⟨-, hgcw⟩, hcd⟩, hK0⟩, hKn⟩, hfin⟩ := hv
      have hwf : GraphColoring.WellFormed (n, E, n) := by
        unfold GraphColoring.Verification.gcCheck at hgcw
        rw [hgc] at hgcw
        cases hc : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
        | none => simp [hc] at hgcw
        | some cs =>
          rw [hc] at hgcw
          exact (GraphColoring.Verification.sound hgcw).1
      refine ⟨⟨hwf, hK0, hKn⟩, ?_⟩
      rcases hfin with h1 | hck
      · subst h1
        exact (feasible_iff hK0).mpr ⟨fun _ => 0, fun j _ => Or.inl (Subsingleton.elim _ _)⟩
      · obtain ⟨cert, hcert⟩ := Option.isSome_iff_exists.mp hcd
        rw [checkRaw_eq hx hcert] at hck
        exact (feasible_iff hK0).mpr (check_sound hKn hck)

end MetaMathlibExt.Complexity.NPComplete.DomaticNumber
