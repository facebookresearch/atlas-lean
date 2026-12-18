/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedKColorabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import Mathlib.Data.List.TakeWhile

/-!
# 3-COLOR reduces to GRAPH K-COLORABILITY for every fixed K ≥ 4

This module proves `col3Dec_polyManyOneRed_fixedKColorability`: for every fixed `k ≥ 4`,
3-COLOR (`Cslib.Complexity.Karp.col3Dec`) has a polynomial-time many-one reduction to
`fixedKColorabilityDec k`.

## The graph construction

Write `k = m + 3`. For a loop-free graph `(n, E)` with endpoints below `n`, the instance is built in
two steps.

* The edge gadgets of `GraphColoring.Hardness`: every edge `(u, v)` is replaced by six edges on
  three fresh vertices, which gives a well-formed edge list on `N = n + 3 |E|` vertices that is
  3-colorable exactly when `(n, E)` is (`GraphColoring.Hardness.colorable_target_iff`).
* `m` apex vertices `N, …, N + m - 1`: the vertex `N + i` is joined to every vertex below it. The
  apex vertices form a clique, so in a proper coloring with `m + 3` colors they take `m` distinct
  colors that no other vertex can use, and the rest of the graph is colored with the remaining
  three. So the extended graph is `(m + 3)`-colorable exactly when the gadget graph is
  3-colorable.

The instance is this graph on `N + m` vertices with `K = m + 3`.

## The reduction

The reduction is the composite of three polynomial-time maps: a reduction of 3-COLOR to SAT (3-COLOR
belongs to NP, and SAT is NP-hard), the reduction `Cslib.Complexity.Karp.reduceCol` of SAT to
3-COLOR, whose outputs are encodings of loop-free graphs with endpoints in range, and a transducer
that writes the instance above for such an encoding. The transducer is an explicit multi-stack
machine. It runs the edge-gadget transducer `GraphColoring.Transducer.prog` as a sub-machine on the
input followed by one extra `1` bit, which makes that machine stop right after the last edge,
before it writes its own vertex count and number of colors. It then writes the apex edges, using
the vertex counter in unary, and finally the vertex count `N + m` and `K = m + 3`.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedKColorability

open Cslib.Complexity Cslib.Complexity.Karp
open GraphColoring (GraphColoringInstance)
open GraphColoring.Hardness

/-! ### Apex vertices -/

-- The edges `(a, j - 1), (a, j - 2), …, (a, 0)` from `a` to the vertices below `j`.
private def row (a : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 => (a, j) :: row a j

-- The apex edges: for each `i < m`, in turn, the edges from the vertex `c + i` to every vertex
-- below it.
private def apexEdges : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | c, m + 1 => row c c ++ apexEdges (c + 1) m

private theorem mem_row {a j : ℕ} {e : ℕ × ℕ} : e ∈ row a j ↔ e.1 = a ∧ e.2 < j := by
  induction j with
  | zero => simp [row]
  | succ j ih =>
    rw [row, List.mem_cons, ih]
    obtain ⟨x, y⟩ := e
    simp only [Prod.mk.injEq]
    omega

private theorem nodup_row (a : ℕ) : ∀ j, (row a j).Nodup
  | 0 => List.nodup_nil
  | j + 1 => by
    rw [row, List.nodup_cons]
    exact ⟨fun h => by simpa using (mem_row.1 h).2, nodup_row a j⟩

private theorem apexEdges_succ' (c m : ℕ) :
    apexEdges c (m + 1) = apexEdges c m ++ row (c + m) (c + m) := by
  induction m generalizing c with
  | zero => simp [apexEdges]
  | succ m ih =>
    rw [apexEdges, ih (c + 1), apexEdges, List.append_assoc]
    congr 3 <;> omega

private theorem mem_apexEdges {c m : ℕ} {e : ℕ × ℕ} :
    e ∈ apexEdges c m ↔ c ≤ e.1 ∧ e.1 < c + m ∧ e.2 < e.1 := by
  induction m generalizing c with
  | zero => simp only [apexEdges, List.not_mem_nil, false_iff]; omega
  | succ m ih =>
    rw [apexEdges, List.mem_append, mem_row, ih]
    omega

private theorem nodup_apexEdges : ∀ c m, (apexEdges c m).Nodup
  | _, 0 => List.nodup_nil
  | c, m + 1 => by
    rw [apexEdges, List.nodup_append]
    refine ⟨nodup_row c c, nodup_apexEdges (c + 1) m, fun a ha b hb hab => ?_⟩
    subst hab
    have h1 := (mem_row.1 ha).1
    have h2 := (mem_apexEdges.1 hb).1
    omega

/-! ### The instance -/

-- The instance for a graph `(n, es)` and `m` apex vertices: the gadget graph on
-- `N = n + 3 |es|` vertices, the apex vertices `N, …, N + m - 1`, and `K = m + 3` colors.
private def targetK (n : ℕ) (es : List (ℕ × ℕ)) (m : ℕ) : GraphColoringInstance :=
  (n + 3 * es.length + m, gad n es ++ apexEdges (n + 3 * es.length) m, m + 3)

private theorem wellFormed_targetK {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (m : ℕ) :
    WellFormed (m + 3) (targetK n es m) := by
  obtain ⟨hn, hm⟩ := gad_good n es n le_rfl hb
  refine ⟨⟨?_, fun e he => ?_⟩, rfl⟩
  · refine List.nodup_append.2 ⟨hn, nodup_apexEdges _ _, fun a ha b hb' hab => ?_⟩
    subst hab
    have h1 := (hm a ha).2.1
    have h2 := (mem_apexEdges.1 hb').1
    omega
  · change e ∈ gad n es ++ apexEdges (n + 3 * es.length) m at he
    change e.1 < n + 3 * es.length + m ∧ e.2 < n + 3 * es.length + m ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ gad n es ++ apexEdges (n + 3 * es.length) m
    rcases List.mem_append.1 he with he | he
    · obtain ⟨-, h1, h2, h3, h4⟩ := hm e he
      refine ⟨by omega, by omega, h3, fun hr => ?_⟩
      rcases List.mem_append.1 hr with hr | hr
      · exact h4 hr
      · have := (mem_apexEdges.1 hr).1
        dsimp only at this
        omega
    · obtain ⟨h1, h2, h3⟩ := mem_apexEdges.1 he
      refine ⟨by omega, by omega, by omega, fun hr => ?_⟩
      rcases List.mem_append.1 hr with hr | hr
      · have := (hm _ hr).2.2.1
        dsimp only at this
        omega
      · have := (mem_apexEdges.1 hr).2.2
        dsimp only at this
        omega

/-! ### Colorings -/

-- Colorability with `k + 1` colors through maps `ℕ → Fin (k + 1)`, for loop-free edge lists in
-- range.
private theorem colorable_iff_exists {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph n es).Colorable (k + 1) ↔ ∃ c : ℕ → Fin (k + 1), ∀ e ∈ es, c e.1 ≠ c e.2 := by
  constructor
  · rintro ⟨C⟩
    refine ⟨fun v => if h : v < n then C ⟨v, h⟩ else 0, fun e he => ?_⟩
    obtain ⟨h1, h2, hne⟩ := hb e he
    simp only [h1, h2, dite_true]
    exact C.valid ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩)
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun i => c i) fun {i j} h => ?_⟩
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    · exact hc _ h
    · exact (hc _ h).symm

-- One apex vertex `a`, joined to every vertex below it, takes a color of its own.
private theorem colorable_row_iff {a k : ℕ} {F : List (ℕ × ℕ)}
    (hF : ∀ e ∈ F, e.1 < a ∧ e.2 < a ∧ e.1 ≠ e.2) :
    (edgeGraph (a + 1) (F ++ row a a)).Colorable (k + 2) ↔ (edgeGraph a F).Colorable (k + 1) := by
  have hF' : ∀ e ∈ F ++ row a a, e.1 < a + 1 ∧ e.2 < a + 1 ∧ e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨h1, h2, h3⟩ := hF e he
      exact ⟨by omega, by omega, h3⟩
    · obtain ⟨h1, h2⟩ := mem_row.1 he
      omega
  rw [colorable_iff_exists hF', colorable_iff_exists hF]
  constructor
  · rintro ⟨c, hc⟩
    have hrow : ∀ v, v < a → c v ≠ c a := fun v hv =>
      (hc (a, v) (List.mem_append_right _ (mem_row.2 ⟨rfl, hv⟩))).symm
    classical
    refine ⟨fun v => if h : c v = c a then 0 else (Fin.exists_succAbove_eq h).choose,
      fun e he => ?_⟩
    obtain ⟨h1, h2, -⟩ := hF e he
    have e1 := hrow _ h1
    have e2 := hrow _ h2
    simp only [e1, e2, dite_false]
    intro heq
    apply hc e (List.mem_append_left _ he)
    rw [← (Fin.exists_succAbove_eq e1).choose_spec, ← (Fin.exists_succAbove_eq e2).choose_spec,
      heq]
  · rintro ⟨c, hc⟩
    refine ⟨fun v => if v < a then (c v).castSucc else Fin.last (k + 1), fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · obtain ⟨h1, h2, -⟩ := hF e he
      simp only [h1, h2, ite_true, ne_eq, Fin.castSucc_inj]
      exact hc e he
    · obtain ⟨h1, h2⟩ := mem_row.1 he
      rw [h1]
      simp only [lt_irrefl, ite_false, h2, ite_true]
      exact fun h => Fin.castSucc_ne_last _ h.symm

-- The apex vertices take `m` colors of their own, and the graph below them is colored with the
-- remaining three.
private theorem colorable_apex_iff {N : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2) :
    ∀ m, (edgeGraph (N + m) (E ++ apexEdges N m)).Colorable (m + 3) ↔
      (edgeGraph N E).Colorable 3
  | 0 => by simp [apexEdges]
  | m + 1 => by
    have hF : ∀ e ∈ E ++ apexEdges N m, e.1 < N + m ∧ e.2 < N + m ∧ e.1 ≠ e.2 := by
      intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨h1, h2, h3⟩ := hE e he
        exact ⟨by omega, by omega, h3⟩
      · obtain ⟨h1, h2, h3⟩ := mem_apexEdges.1 he
        omega
    rw [apexEdges_succ', ← List.append_assoc, ← Nat.add_assoc,
      show m + 1 + 3 = (m + 2) + 2 by omega, colorable_row_iff hF]
    exact colorable_apex_iff hE m

-- On encodings of loop-free graphs with endpoints in range, the instance answers as 3-COLOR does.
private theorem fixedKColorabilityDec_targetK {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (m : ℕ) :
    fixedKColorabilityDec (m + 3) (BitstringEncoding.bitEncode (targetK n es m)) =
      col3Dec (encodeE n es) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨-, hm⟩ := gad_good n es n le_rfl hb'
  have hE : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hm e he).2.1, (hm e he).2.2.1, (hm e he).2.2.2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [fixedKColorabilityDec, BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  change WellFormed (m + 3) (targetK n es m) ∧
      (edgeGraph (n + 3 * es.length + m)
        (gad n es ++ apexEdges (n + 3 * es.length) m)).Colorable (m + 3) ↔ _
  rw [colorable_apex_iff hE m, ← colorable_target_iff hb]
  exact ⟨fun h => ⟨hb', h.2⟩, fun h => ⟨wellFormed_targetK hb' m, h.2⟩⟩

/-! ### The transducer -/

section Transducer

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open GraphColoring.Transducer

-- The converter call sites of the apex phase: the lower endpoint of an apex edge (the inner
-- counter, written raw), its apex endpoint (the vertex counter, framed), and the final vertex
-- count (the vertex counter, framed).
private inductive ASite | lo | hi | fin
  deriving DecidableEq

-- The labels: those of the edge-gadget transducer and the new ones.
private inductive ALab
  | old (l : Lab)
  | a1 | a2 | a3 | c1 | c2 | init | outer | cpA | cpB | inner
  | cp1 (s : ASite) | cp2 (s : ASite) | un (s : ASite) (l : UnaryNat.Lab)
  | fr | incr | f1 | f2 | f3 | f4 | halt
  deriving DecidableEq

private def ASite.src : ASite → Src
  | .lo => .v
  | .hi => .c
  | .fin => .c

private def ASite.framed : ASite → Bool
  | .lo => false
  | _ => true

private def ASite.next : ASite → ALab
  | .lo => .cp1 .hi
  | .hi => .fr
  | .fin => .halt

private def ASite.unLabel (s : ASite) (l : UnaryNat.Lab) : ALab :=
  if l = .done then s.next else .un s l

-- The identity embedding of the edge-gadget transducer's stacks.
private def idE : SEmb Γ Γ := ⟨id, injective_id, fun _ => Equiv.refl _⟩

-- The program for `m` apex vertices. Phase 0 (`a1`-`a3`) puts a `1` bit below the input. Phase 1
-- is the edge-gadget transducer; it stops at its exit label `done` at the end of the input. Phase
-- 2 clears the endpoint stacks (`c1`, `c2`), counts the apex vertices on `uu` (`init`, `outer`),
-- copies the vertex counter onto `vv` (`cpA`, `cpB`), writes one apex edge per unit of `vv`
-- (`inner`, two converter calls and `fr`), increments the vertex counter (`incr`), and finally
-- writes `K = m + 3`, the framed edge list and the vertex count (`f1`-`f4`, converter call `fin`).
private def aprog (m : ℕ) : ALab → TM2.Stmt Γ ALab Bool
  | .old l => if l = .done then .goto fun _ => .c1 else mapS idE ALab.old (prog l)
  | .a1 => moveB (.own .inp) (.own .tmp) some id .a1 .a2
  | .a2 => .push (.own .inp) (fun _ => true) <| .goto fun _ => .a3
  | .a3 => moveB (.own .tmp) (.own .inp) some id .a3 (.old .rdN)
  | .c1 => moveB (.own .uu) (.own .gb) some id .c1 .c2
  | .c2 => moveB (.own .vv) (.own .gb) some id .c2 .init
  | .init => emit (.own .uu) (List.replicate m true) .outer
  | .outer => .pop (.own .uu) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .cpA) (.goto fun _ => .f1)
  | .cpA => moveB (.own .cnt) (.own .tmp) some id .cpA .cpB
  | .cpB => splitB (.own .tmp) (.own .cnt) (.own .vv) some id id .cpB .inner
  | .inner => .pop (.own .vv) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .cp1 .lo) (.goto fun _ => .incr)
  | .cp1 s => moveB (.own s.src.stack) (.own .tmp) some id (.cp1 s) (.cp2 s)
  | .cp2 s => splitB (.own .tmp) (.own s.src.stack) (.ss .A) some id (fun _ => EmitSS.U)
      (.cp2 s) (.un s (.emit .hv))
  | .un s l => mapS emb s.unLabel (UnaryNat.prog s.framed l)
  | .fr => emitFrame (.ss .O) (.own .acc) some id .fr .inner
  | .incr => .push (.own .cnt) (fun _ => true) <| .goto fun _ => .outer
  | .f1 => emitR (.ss .O) (Computability.encodeNat (m + 3)) .f2
  | .f2 => moveB (.own .acc) (.own .pay) some id .f2 .f3
  | .f3 => emitFrame (.own .pay) (.own .acc) some id .f3 .f4
  | .f4 => moveB (.own .acc) (.ss .O) some id .f4 (.cp1 .fin)
  | .halt => .halt

private theorem embeds_old (m : ℕ) : Embeds idE ALab.old prog (aprog m) := by
  intro l
  by_cases h : l = .done
  · subst h
    exact Or.inr rfl
  · left
    simp only [aprog, h, ite_false]

-- A run of the edge-gadget transducer is a run of the new machine.
private theorem lift (m : ℕ) {B : ℕ} {l l' : Lab} {w w' : Bool} {S T : ∀ k, List (Γ k)}
    (h : RunLe prog B ⟨some l, w, S⟩ ⟨some l', w', T⟩) :
    RunLe (aprog m) B ⟨some (.old l), w, S⟩ ⟨some (.old l'), w', T⟩ := by
  have ha : Agree idE S S := fun k => by change S k = (S k).map id; simp
  obtain ⟨V, hv, he, -⟩ := runLe_embed ALab.old (embeds_old m) h ha
  have hVT : V = T := by
    funext k
    have hk : V k = (T k).map id := he k
    simpa using hk
  subst hVT
  exact hv

private theorem embeds_site (m : ℕ) (s : ASite) :
    Embeds emb s.unLabel (UnaryNat.prog s.framed) (aprog m) := by
  intro l
  by_cases h : l = .done
  · subst h
    exact Or.inr rfl
  · left
    simp only [ASite.unLabel, h, ite_false]
    rfl

/-! #### Phase 0: a `1` bit below the input -/

private theorem phase0_run (m : ℕ) (x : List Bool) :
    ∃ w, RunLe (aprog m) (2 * x.length + 3) ⟨some .a1, false, cfg x 0 0 0 [] [] [] []⟩
      ⟨some (.old .rdN), w, cfg (x ++ [true]) 0 0 0 [] [] [] []⟩ := by
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := aprog m) (self := ALab.a1)
    (next := .a2) (a := K.own .inp) (b := .own .tmp) (d := some) (g := id) rfl (by simp)
    x x [] false (cfg x 0 0 0 [] [] [] []) (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have r₂ : Run (aprog m) 1 ⟨some .a2, w₁, S₁⟩
      ⟨some .a3, w₁, update S₁ (K.own .inp) [true]⟩ := by
    apply Run.single
    simp only [aprog, TM2.stepAux, h1a]
  set S₂ := update S₁ (K.own .inp) [true] with hS₂
  obtain ⟨w₃, S₃, r₃, h3a, h3b, h3f⟩ := moveB_run (M := aprog m) (self := ALab.a3)
    (next := .old .rdN) (a := K.own .tmp) (b := .own .inp) (d := some) (g := id) rfl (by simp)
    x.reverse x.reverse [] w₁ S₂
    (by rw [hS₂, update_of_ne (by simp), h1b]; simp [cfg]) (by simp [IsBitBlock]) rfl
  have e : S₃ = cfg (x ++ [true]) 0 0 0 [] [] [] [] := by
    apply cfg_ext
    · intro k hk
      rw [h3f _ (by simp) (by simp), hS₂, update_of_ne (by simp), h1f _ (by simp) (by simp)]
      exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · rw [h3f _ (by simp) (by simp), hS₂, update_of_ne (by simp), h1f _ (by simp) (by simp)]
      rfl
    · rw [h3b, hS₂, update_self]; simp
    rotate_left 3
    · exact h3a
    all_goals
      rw [h3f _ (by simp) (by simp), hS₂, update_of_ne (by simp), h1f _ (by simp) (by simp)]
      rfl
  subst e
  exact ⟨w₃, (((r₁.trans r₂).trans r₃).le (by simp; omega))⟩

/-! #### Converter calls -/

-- The number written at a converter call site, and the bits written above the current output.
private def ASite.val (s : ASite) (c u v : ℕ) : ℕ := s.src.val c u v

private def ASite.out (s : ASite) (c u v : ℕ) : List Bool :=
  if s.framed then delimit (Computability.encodeNat (s.val c u v))
  else Computability.encodeNat (s.val c u v)

-- One converter call: copy the source count into the converter and convert it.
private theorem site_run (m : ℕ) (s : ASite) (x : List Bool) (c u v : ℕ) (o acc g : List Bool)
    (w : Bool) :
    ∃ w', RunLe (aprog m) (720 * s.val c u v + 400)
      ⟨some (.cp1 s), w, cfg x c u v o acc [] g⟩
      ⟨some s.next, w', cfg x c u v (s.out c u v ++ o) acc [] g⟩ := by
  set n := s.val c u v with hn
  have hsrc : s.src.stack ≠ Own.tmp := by cases s <;> decide
  have hsv : cfg x c u v o acc [] g (.own s.src.stack) = List.replicate n true := by
    rw [cfg_src]; rfl
  -- copy the source onto the buffer
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := aprog m) (self := ALab.cp1 s)
    (next := .cp2 s) (a := K.own s.src.stack) (b := .own .tmp) (d := some) (g := id) rfl
    (by simp [hsrc]) (List.replicate n true) (List.replicate n true) [] w
    (cfg x c u v o acc [] g) (by rw [hsv]; simp) (by simp [IsBitBlock]) rfl
  -- copy it back and into the converter's counter
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := aprog m) (self := ALab.cp2 s)
    (next := .un s (.emit .hv)) (a := K.own .tmp) (b := .own s.src.stack) (c := .ss .A)
    (d := some) (gb := id) (gc := fun _ => EmitSS.U) rfl (by simp [Ne.symm hsrc]) (by simp)
    (by simp) id (fun _ => rfl) (List.replicate n true) [] w₁ S₁ rfl (by simpa [cfg] using h1b)
  have hA2 : S₂ (.ss .A) = cnt EmitSS.U n := by
    rw [h2c, h1f _ (by simp) (by simp)]
    simp [cfg, cnt]
  have hss2 : ∀ k, k ≠ EmitSS.K.A → S₂ (.ss k) = cfg x c u v o acc [] g (.ss k) := by
    intro k hk
    rw [h2f _ (by simp) (by simp) (by simpa using hk), h1f _ (by simp) (by simp)]
  have hown2 : ∀ q, S₂ (.own q) = cfg x c u v o acc [] g (.own q) := by
    intro q
    by_cases hq : q = Own.tmp
    · subst hq; rw [h2a]; rfl
    by_cases hq' : q = s.src.stack
    · subst hq'; rw [h2b, h1a, hsv]; simp
    · rw [h2f _ (by simpa using hq) (by simpa using hq') (by simp),
        h1f _ (by simpa using hq') (by simpa using hq)]
  -- the embedded converter
  let Si : ∀ k, List (EmitSS.Γ k) := fun k => S₂ (.ss k)
  have hag : Agree emb Si S₂ := fun k => by change S₂ (.ss k) = (S₂ (.ss k)).map id; simp
  have hstart : s.unLabel (.emit .hv) = .un s (.emit .hv) := by simp [ASite.unLabel]
  have hdone : s.unLabel .done = s.next := by simp [ASite.unLabel]
  have finish : ∀ (w₂ : Bool) (U : ∀ k, List (EmitSS.Γ k)) (B : ℕ),
      RunLe (UnaryNat.prog s.framed) B ⟨some (.emit .hv), false, Si⟩
        ⟨some .done, w₂, U⟩ →
      U .O = s.out c u v ++ o → (∀ k, k ≠ EmitSS.K.O → U k = []) →
      B ≤ 710 * n + 306 →
      ∃ w', RunLe (aprog m) (720 * n + 400)
        ⟨some (.cp1 s), w, cfg x c u v o acc [] g⟩
        ⟨some s.next, w', cfg x c u v (s.out c u v ++ o) acc [] g⟩ := by
    intro w₂ U B hr hUO hU hB
    obtain ⟨T, hT, hTa, hTf⟩ := runLe_embed s.unLabel (embeds_site m s) hr hag
    rw [hstart, hdone] at hT
    have hTss : ∀ k, T (.ss k) = U k := fun k => by
      have := hTa k; change T (.ss k) = (U k).map id at this; simpa using this
    have hTeq : T = cfg x c u v (s.out c u v ++ o) acc [] g := by
      apply cfg_ext
      · intro k hk; rw [hTss, hU k hk]
      · rw [hTss, hUO]
      all_goals first
        | (rw [hTf _ (fun k => by simp [emb])]; exact hown2 _)
    subst hTeq
    refine ⟨w₂, (((r₁.trans r₂).le le_rfl).trans hT).mono ?_⟩
    simp only [List.length_replicate]
    omega
  cases hf : s.framed
  · obtain ⟨w₂, U, hr, hUO, hUA, hUH, hUT, hUX, hUf⟩ := UnaryNat.run_raw n o false Si hA2
      ((hss2 .H (by decide)).trans rfl) ((hss2 .T (by decide)).trans rfl)
      ((hss2 .O (by decide)).trans rfl) ((hss2 .X (by decide)).trans rfl)
    rw [hf] at finish
    refine finish w₂ U _ hr (by simp [hUO, ASite.out, hf, hn]) (fun k hk => ?_) le_rfl
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    by_cases hkX : k = .X; · subst hkX; exact hUX
    rw [hUf k hkA hkH hkT hk hkX]
    exact (hss2 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)
  · obtain ⟨U, hr, hUO, hUA, hUH, hUT, hUf⟩ := UnaryNat.run_framed n o false Si hA2
      ((hss2 .H (by decide)).trans rfl) ((hss2 .T (by decide)).trans rfl)
      ((hss2 .O (by decide)).trans rfl)
    rw [hf] at finish
    refine finish false U _ hr (by simp [hUO, ASite.out, hf, hn]) (fun k hk => ?_) (by omega)
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    rw [hUf k hkA hkH hkT hk]
    exact (hss2 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)

/-! #### Phase 2: the apex edges -/

private theorem cfg_update_uu (x : List Bool) (c u u' v : ℕ) (o acc pay g : List Bool) :
    update (cfg x c u v o acc pay g) (.own .uu) (List.replicate u' true) =
      cfg x c u' v o acc pay g := by
  funext k
  rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [cfg]

private theorem cfg_update_vv (x : List Bool) (c u v v' : ℕ) (o acc pay g : List Bool) :
    update (cfg x c u v o acc pay g) (.own .vv) (List.replicate v' true) =
      cfg x c u v' o acc pay g := by
  funext k
  rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [cfg]

private theorem outer_pop (m : ℕ) (x : List Bool) (c u v : ℕ) (o acc pay g : List Bool)
    (w : Bool) :
    Run (aprog m) 1 ⟨some .outer, w, cfg x c (u + 1) v o acc pay g⟩
      ⟨some .cpA, true, cfg x c u v o acc pay g⟩ := by
  apply Run.single
  rw [← cfg_update_uu x c (u + 1) u v]
  simp [aprog, TM2.stepAux, cfg, List.replicate_succ]

private theorem outer_empty (m : ℕ) (x : List Bool) (c v : ℕ) (o acc pay g : List Bool)
    (w : Bool) :
    Run (aprog m) 1 ⟨some .outer, w, cfg x c 0 v o acc pay g⟩
      ⟨some .f1, false, cfg x c 0 v o acc pay g⟩ := by
  apply Run.single
  conv_rhs => rw [← cfg_update_uu x c 0 0 v]
  simp [aprog, TM2.stepAux, cfg]

private theorem inner_pop (m : ℕ) (x : List Bool) (c u v : ℕ) (o acc pay g : List Bool)
    (w : Bool) :
    Run (aprog m) 1 ⟨some .inner, w, cfg x c u (v + 1) o acc pay g⟩
      ⟨some (.cp1 .lo), true, cfg x c u v o acc pay g⟩ := by
  apply Run.single
  rw [← cfg_update_vv x c u (v + 1) v]
  simp [aprog, TM2.stepAux, cfg, List.replicate_succ]

private theorem inner_empty (m : ℕ) (x : List Bool) (c u : ℕ) (o acc pay g : List Bool)
    (w : Bool) :
    Run (aprog m) 1 ⟨some .inner, w, cfg x c u 0 o acc pay g⟩
      ⟨some .incr, false, cfg x c u 0 o acc pay g⟩ := by
  apply Run.single
  conv_rhs => rw [← cfg_update_vv x c u 0 0]
  simp [aprog, TM2.stepAux, cfg]

private theorem incr_step (m : ℕ) (x : List Bool) (c u v : ℕ) (o acc pay g : List Bool)
    (w : Bool) :
    Run (aprog m) 1 ⟨some .incr, w, cfg x c u v o acc pay g⟩
      ⟨some .outer, w, cfg x (c + 1) u v o acc pay g⟩ := by
  apply Run.single
  rw [← cfg_update_cnt x c (c + 1) u v]
  simp [aprog, TM2.stepAux, cfg, List.replicate_succ]

-- Copy the vertex counter onto the inner counter.
private theorem copy_run (m : ℕ) (x : List Bool) (c u : ℕ) (o acc g : List Bool) (w : Bool) :
    ∃ w', RunLe (aprog m) (2 * c + 2) ⟨some .cpA, w, cfg x c u 0 o acc [] g⟩
      ⟨some .inner, w', cfg x c u c o acc [] g⟩ := by
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := aprog m) (self := ALab.cpA)
    (next := .cpB) (a := K.own .cnt) (b := .own .tmp) (d := some) (g := id) rfl (by simp)
    (List.replicate c true) (List.replicate c true) [] w (cfg x c u 0 o acc [] g)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := aprog m) (self := ALab.cpB)
    (next := .inner) (a := K.own .tmp) (b := .own .cnt) (c := .own .vv) (d := some)
    (gb := id) (gc := id) rfl (by simp) (by simp) (by simp) id (fun _ => rfl)
    (List.replicate c true) [] w₁ S₁ rfl (by simpa [cfg] using h1b)
  have e : S₂ = cfg x c u c o acc [] g := by
    apply cfg_ext
    · intro k hk
      rw [h2f _ (by simp) (by simp) (by simp), h1f _ (by simp) (by simp)]
      exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · rw [h2f _ (by simp) (by simp) (by simp), h1f _ (by simp) (by simp)]; rfl
    · rw [h2f _ (by simp) (by simp) (by simp), h1f _ (by simp) (by simp)]; rfl
    · rw [h2b, h1a]; simp
    · rw [h2f _ (by simp) (by simp) (by simp), h1f _ (by simp) (by simp)]; rfl
    · rw [h2c, h1f _ (by simp) (by simp)]; simp [cfg]
    · exact h2a
    all_goals
      rw [h2f _ (by simp) (by simp) (by simp), h1f _ (by simp) (by simp)]; rfl
  subst e
  exact ⟨false, ((r₁.trans r₂).le (by simp; omega))⟩

-- One apex edge `(c, v)`: write `v` raw, then `c` framed, and frame the pair onto the reversed
-- accumulator.
private theorem pair_step (m : ℕ) (c u v : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w', RunLe (aprog m) (1450 * (c + v) + 810)
      ⟨some .inner, w, cfg [] c u (v + 1) [] acc [] g⟩
      ⟨some .inner, w', cfg [] c u v [] ((pairBits c v).reverse ++ acc) [] g⟩ := by
  have r₀ := inner_pop m [] c u v [] acc [] g w
  obtain ⟨w₁, r₁⟩ := site_run m .lo [] c u v [] acc g true
  obtain ⟨w₂, r₂⟩ := site_run m .hi [] c u v (ASite.out .lo c u v ++ []) acc g w₁
  set P := ASite.out .hi c u v ++ (ASite.out .lo c u v ++ []) with hP
  have hPe : P = delimit (Computability.encodeNat c) ++ Computability.encodeNat v := by
    simp [hP, ASite.out, ASite.framed, ASite.val, ASite.src, Src.val]
  obtain ⟨S, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := aprog m) (self := ALab.fr)
    (next := .inner) (a := K.ss .O) (b := .own .acc) (d := some) (g := id) rfl (by simp)
    id (fun _ => rfl) P [] w₂ (cfg [] c u v P acc [] g) rfl (by simp [cfg])
  have hS : S = cfg [] c u v [] ((pairBits c v).reverse ++ acc) [] g := by
    apply cfg_ext
    · intro k hk
      rw [h3f _ (by simpa using hk) (by simp)]
      exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · exact h3a
    all_goals first
      | (rw [h3b]; simp [cfg, pairBits, hPe])
      | (rw [h3f _ (by simp) (by simp)]; rfl)
  subst hS
  refine ⟨false, (((r₀.le le_rfl).trans r₁).trans r₂ |>.trans (r₃.le le_rfl)).mono ?_⟩
  have hl := pairBits_length_le c v
  have : P.length ≤ (pairBits c v).length := by
    rw [hPe, pairBits, length_delimit]; omega
  simp only [ASite.val, ASite.src, Src.val]
  omega

private theorem bitEncode_cons (p q : ℕ) (l : List (ℕ × ℕ)) :
    bitEncode ((p, q) :: l) = pairBits p q ++ bitEncode l := rfl

private theorem bitEncode_append (l₁ l₂ : List (ℕ × ℕ)) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  change ((l₁ ++ l₂).map bitEncode |>.map delimit).flatten =
    (l₁.map bitEncode |>.map delimit).flatten ++ (l₂.map bitEncode |>.map delimit).flatten
  simp

-- The inner loop: the apex edges `(c, v - 1), …, (c, 0)`, then the vertex counter is incremented.
private theorem inner_run (m c u : ℕ) (g : List Bool) :
    ∀ (v : ℕ) (acc : List Bool) (w : Bool), ∃ w', RunLe (aprog m)
      (v * (1450 * (c + v) + 810) + 2)
      ⟨some .inner, w, cfg [] c u v [] acc [] g⟩
      ⟨some .outer, w', cfg [] (c + 1) u 0 [] ((bitEncode (row c v)).reverse ++ acc) [] g⟩
  | 0, acc, w => by
    have r₀ := inner_empty m [] c u [] acc [] g w
    have r₁ := incr_step m [] c u 0 [] acc [] g false
    have e : (bitEncode (row c 0)).reverse ++ acc = acc := rfl
    rw [e]
    exact ⟨false, (r₀.trans r₁).le (by omega)⟩
  | v + 1, acc, w => by
    obtain ⟨w₁, r₁⟩ := pair_step m c u v acc g w
    obtain ⟨w₂, r₂⟩ := inner_run m c u g v ((pairBits c v).reverse ++ acc) w₁
    have e : (bitEncode (row c v)).reverse ++ ((pairBits c v).reverse ++ acc) =
        (bitEncode (row c (v + 1))).reverse ++ acc := by
      rw [row, bitEncode_cons]; simp
    rw [e] at r₂
    refine ⟨w₂, (r₁.trans r₂).mono ?_⟩
    nlinarith

-- The step bound of the outer loop.
private def ob : ℕ → ℕ → ℕ
  | _, 0 => 1
  | c, j + 1 => 2 * c + 4 + (c * (1450 * (c + c) + 810) + 2) + ob (c + 1) j

-- The outer loop: `j` apex vertices, starting at the vertex counter `c`.
private theorem outer_run (m : ℕ) (g : List Bool) :
    ∀ (j c : ℕ) (acc : List Bool) (w : Bool), ∃ w', RunLe (aprog m) (ob c j)
      ⟨some .outer, w, cfg [] c j 0 [] acc [] g⟩
      ⟨some .f1, w', cfg [] (c + j) 0 0 [] ((bitEncode (apexEdges c j)).reverse ++ acc) [] g⟩
  | 0, c, acc, w => by
    have r₀ := outer_empty m [] c 0 [] acc [] g w
    exact ⟨false, r₀.le (by simp [ob])⟩
  | j + 1, c, acc, w => by
    have r₀ := outer_pop m [] c j 0 [] acc [] g w
    obtain ⟨w₁, r₁⟩ := copy_run m [] c j [] acc g true
    obtain ⟨w₂, r₂⟩ := inner_run m c j g c acc w₁
    obtain ⟨w₃, r₃⟩ := outer_run m g j (c + 1) ((bitEncode (row c c)).reverse ++ acc) w₂
    have e : (bitEncode (apexEdges (c + 1) j)).reverse ++
        ((bitEncode (row c c)).reverse ++ acc) =
        (bitEncode (apexEdges c (j + 1))).reverse ++ acc := by
      rw [apexEdges, bitEncode_append]; simp
    rw [e, show c + 1 + j = c + (j + 1) by omega] at r₃
    refine ⟨w₃, ((((r₀.le le_rfl).trans r₁).trans r₂).trans r₃).mono ?_⟩
    simp only [ob]
    omega

-- The end: write `K = m + 3`, frame the accumulated edge list, and write the vertex count.
private theorem final_run (m C : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe (aprog m) (4 * acc.length + 720 * C + 410)
      ⟨some .f1, w, cfg [] C 0 0 [] acc [] g⟩ ⟨some .halt, w', T⟩ ∧
      T (.ss .O) = delimit (Computability.encodeNat C) ++ delimit acc.reverse ++
        Computability.encodeNat (m + 3) := by
  have r₁ := emitR_run (M := aprog m) (self := ALab.f1) (next := .f2) (k := K.ss .O)
    (ys := Computability.encodeNat (m + 3)) rfl w (cfg [] C 0 0 [] acc [] g)
  rw [cfg_update_O] at r₁
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := aprog m) (self := ALab.f2) (next := .f3)
    (a := K.own .acc) (b := .own .pay) (d := some) (g := id) rfl (by simp) acc acc [] w
    (cfg [] C 0 0 (Computability.encodeNat (m + 3) ++ []) acc [] g) (by simp [cfg])
    (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg [] C 0 0 (Computability.encodeNat (m + 3)) [] acc.reverse g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; simp [cfg])
  subst e₂
  obtain ⟨S₃, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := aprog m) (self := ALab.f3) (next := .f4)
    (a := K.own .pay) (b := .own .acc) (d := some) (g := id) rfl (by simp) id (fun _ => rfl)
    acc.reverse [] w₂ (cfg [] C 0 0 (Computability.encodeNat (m + 3)) [] acc.reverse g) rfl
    (by simp [cfg])
  have e₃ : S₃ = cfg [] C 0 0 (Computability.encodeNat (m + 3)) (delimit acc.reverse).reverse
      [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h3f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h3a)
      | (simpa [cfg] using h3b)
      | (rw [h3f _ (by simp) (by simp)]; simp [cfg])
  subst e₃
  obtain ⟨w₄, S₄, r₄, h4a, h4b, h4f⟩ := moveB_run (M := aprog m) (self := ALab.f4)
    (next := .cp1 .fin) (a := K.own .acc) (b := .ss .O) (d := some) (g := id) rfl (by simp)
    (delimit acc.reverse).reverse (delimit acc.reverse).reverse [] false
    (cfg [] C 0 0 (Computability.encodeNat (m + 3)) (delimit acc.reverse).reverse [] g)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₄ : S₄ = cfg [] C 0 0 (delimit acc.reverse ++ Computability.encodeNat (m + 3)) [] []
      g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h4f _ (by simp) (by simpa using hk)];
          exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h4a)
      | (simpa [cfg] using h4b)
      | (rw [h4f _ (by simp) (by simp)]; simp [cfg])
  subst e₄
  obtain ⟨w₅, r₅⟩ := site_run m .fin [] C 0 0
    (delimit acc.reverse ++ Computability.encodeNat (m + 3)) [] g w₄
  refine ⟨w₅, _, (((r₁.trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅ |>.mono ?_, ?_⟩
  · have : ASite.val .fin C 0 0 = C := rfl
    simp only [List.length_reverse, length_delimit, this]
    omega
  · have : ASite.out .fin C 0 0 = delimit (Computability.encodeNat C) := rfl
    simp [cfg, this]

-- Phase 2: from the exit of the edge-gadget transducer to the halting label.
private theorem phase2_run (m C u v : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe (aprog m)
      (u + v + 4 + ob C m +
        (4 * (acc.length + (bitEncode (apexEdges C m)).length) + 720 * (C + m) + 410))
      ⟨some (.old .done), w, cfg [] C u v [] acc [] g⟩ ⟨some .halt, w', T⟩ ∧
      T (.ss .O) = delimit (Computability.encodeNat (C + m)) ++
        delimit (acc.reverse ++ bitEncode (apexEdges C m)) ++
          Computability.encodeNat (m + 3) := by
  have r₀ : Run (aprog m) 1 ⟨some (.old .done), w, cfg [] C u v [] acc [] g⟩
      ⟨some .c1, w, cfg [] C u v [] acc [] g⟩ := Run.single (by simp [aprog, TM2.stepAux])
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := aprog m) (self := ALab.c1) (next := .c2)
    (a := K.own .uu) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate u true) (List.replicate u true) [] w (cfg [] C u v [] acc [] g)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₁ : S₁ = cfg [] C 0 v [] acc [] (List.replicate u true ++ g) := by
    apply cfg_ext
    · intro k hk; rw [h1f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · rw [h1f _ (by simp) (by simp)]; rfl
    all_goals first
      | (simpa [cfg] using h1a)
      | (simpa [cfg] using h1b)
      | (rw [h1f _ (by simp) (by simp)]; rfl)
  subst e₁
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := aprog m) (self := ALab.c2)
    (next := .init) (a := K.own .vv) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate v true) (List.replicate v true) [] w₁
    (cfg [] C 0 v [] acc [] (List.replicate u true ++ g))
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg [] C 0 0 [] acc []
      (List.replicate v true ++ (List.replicate u true ++ g)) := by
    apply cfg_ext
    · intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · rw [h2f _ (by simp) (by simp)]; rfl
    all_goals first
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; rfl)
  subst e₂
  set g₂ := List.replicate v true ++ (List.replicate u true ++ g)
  have r₃ : Run (aprog m) 1 ⟨some .init, w₂, cfg [] C 0 0 [] acc [] g₂⟩
      ⟨some .outer, w₂, cfg [] C m 0 [] acc [] g₂⟩ := by
    have h := emit_run (M := aprog m) (self := ALab.init) (next := .outer) (k := K.own .uu)
      (xs := List.replicate m true) rfl w₂ (cfg [] C 0 0 [] acc [] g₂)
    rwa [show (List.replicate m true).reverse ++ cfg [] C 0 0 [] acc [] g₂ (.own .uu) =
      List.replicate m true by simp [cfg], cfg_update_uu] at h
  obtain ⟨w₄, r₄⟩ := outer_run m g₂ m C acc w₂
  obtain ⟨w₅, T, r₅, hT⟩ := final_run m (C + m) ((bitEncode (apexEdges C m)).reverse ++ acc)
    g₂ w₄
  refine ⟨w₅, T, ((((r₀.trans r₁).trans r₂).trans r₃).le le_rfl |>.trans r₄ |>.trans r₅).mono ?_,
    ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_replicate]
    omega
  · rw [hT]; simp

/-! #### Phase 1: the edge loop -/

-- The edge loop of the edge-gadget transducer on a rest `r` of its input: the final vertex counter
-- and the gadget bits. It stops when the input ends inside an edge.
private def loopT (c : ℕ) (r : List Bool) : ℕ × List Bool :=
  match h₁ : r.dropWhile id with
  | [] => (c, [])
  | _ :: s =>
    match h₂ : s.dropWhile id with
    | [] => (c, [])
    | _ :: t =>
      have : t.length < r.length := by
        have a := List.length_dropWhile_le id r
        have b := List.length_dropWhile_le id s
        rw [h₁] at a; rw [h₂] at b
        simp only [List.length_cons] at a b
        omega
      ((loopT (c + 3) t).1, gadBits (ones r) (ones s) c ++ (loopT (c + 3) t).2)
termination_by r.length

private theorem loopT_nil₁ {c : ℕ} {r : List Bool} (h₁ : r.dropWhile id = []) :
    loopT c r = (c, []) := by
  rw [loopT]
  split
  · rfl
  · rename_i h; rw [h₁] at h; cases h

private theorem loopT_nil₂ {c : ℕ} {r s : List Bool} {b : Bool}
    (h₁ : r.dropWhile id = b :: s) (h₂ : s.dropWhile id = []) : loopT c r = (c, []) := by
  rw [loopT]
  split
  · rename_i h; simp [h₁] at h
  · rename_i s' h
    rw [h₁] at h
    obtain ⟨-, rfl⟩ := List.cons.inj h
    split
    · rfl
    · rename_i h'; rw [h₂] at h'; cases h'

private theorem loopT_cons {c : ℕ} {r s t : List Bool} {b b' : Bool}
    (h₁ : r.dropWhile id = b :: s) (h₂ : s.dropWhile id = b' :: t) :
    loopT c r = ((loopT (c + 3) t).1, gadBits (ones r) (ones s) c ++ (loopT (c + 3) t).2) := by
  rw [loopT]
  split
  · rename_i h; rw [h₁] at h; cases h
  · rename_i s' h
    rw [h₁] at h
    obtain ⟨-, rfl⟩ := List.cons.inj h
    split
    · rename_i h'; rw [h₂] at h'; cases h'
    · rename_i t' h'
      rw [h₂] at h'
      obtain ⟨-, rfl⟩ := List.cons.inj h'
      rfl

-- On a rest of the input that ends with a `1` bit, the edge loop ends at the exit label `done`.
private theorem loopT_run (m : ℕ) (r : List Bool) (hr : r.getLast? = some true) (c : ℕ)
    (acc g : List Bool) (w : Bool) :
    ∃ w' u v g', RunLe (aprog m) (bnd c r.length acc.length)
      ⟨some (.old .top), w, cfg r c 0 0 [] acc [] g⟩
      ⟨some (.old .done), w', cfg [] (loopT c r).1 u v [] ((loopT c r).2.reverse ++ acc) [] g'⟩ ∧
      u + v ≤ r.length := by
  have hx : r ≠ [] := by rintro rfl; simp at hr
  have hsplit := ones_split r
  have r₀ := lift m ((top_step r hx c 0 0 [] acc [] g w).le le_rfl)
  cases h₁ : r.dropWhile id with
  | nil =>
    rw [h₁, List.append_nil] at hsplit
    obtain ⟨w₁, r₁⟩ := rdU_run (ones r) [] rfl c acc g true
    rw [List.append_nil, ← hsplit] at r₁
    have r₂ := pop_fail .popU .rdV rfl c (ones r) 0 [] acc [] g w₁
    rw [loopT_nil₁ h₁]
    refine ⟨false, ones r, 0, g,
      ((r₀.trans (lift m (r₁.le le_rfl))).trans (lift m (r₂.le le_rfl))).mono ?_, ?_⟩
    · have : ones r ≤ r.length := by rw [length_split r]; omega
      simp only [bnd]; nlinarith
    · have : ones r ≤ r.length := by rw [length_split r]; omega
      omega
  | cons b s =>
    have hb := head_false h₁
    subst hb
    rw [h₁] at hsplit
    have hsplit' := ones_split s
    obtain ⟨w₁, r₁⟩ := rdU_run (ones r) (false :: s) rfl c acc g true
    rw [← hsplit] at r₁
    have r₂ := pop_step .popU .rdV rfl (false :: s) c (ones r) 0 [] acc [] g w₁ false s rfl
    cases h₂ : s.dropWhile id with
    | nil =>
      rw [h₂, List.append_nil] at hsplit'
      obtain ⟨w₃, r₃⟩ := rdV_run (ones s) [] rfl c (ones r) acc g true
      rw [List.append_nil, ← hsplit'] at r₃
      have r₄ := pop_fail .popV (.cp1 0) rfl c (ones r) (ones s) [] acc [] g w₃
      rw [loopT_nil₂ h₁ h₂]
      have h1 : ones r + 1 + s.length ≤ r.length := by
        rw [length_split r, h₁, List.length_cons]; omega
      have h2 : ones s ≤ s.length := by rw [length_split s]; omega
      refine ⟨false, ones r, ones s, g,
        ((((r₀.trans (lift m (r₁.le le_rfl))).trans (lift m (r₂.le le_rfl))).trans
          (lift m (r₃.le le_rfl))).trans (lift m (r₄.le le_rfl))).mono ?_, by omega⟩
      simp only [bnd]; nlinarith
    | cons b' t =>
      have hb' := head_false h₂
      subst hb'
      rw [h₂] at hsplit'
      have hx' : r = List.replicate (ones r) true ++ false ::
          (List.replicate (ones s) true ++ false :: t) := by
        have h := hsplit
        rw [hsplit'] at h
        exact h
      obtain ⟨w₁, g₁, re⟩ := edge_run (ones r) (ones s) t c acc g w
      rw [← hx'] at re
      have hlt : t.length + ones r + ones s + 2 = r.length := by
        rw [length_split r, h₁, List.length_cons, length_split s, h₂, List.length_cons]; omega
      have ht : t.getLast? = some true := by
        have e : r = ((List.replicate (ones r) true ++ false :: List.replicate (ones s) true) ++
            [false]) ++ t := by
          conv_lhs => rw [hx']
          simp
        rw [e, List.getLast?_append, List.getLast?_concat] at hr
        cases h : t.getLast? with
        | none => rw [h] at hr; simp at hr
        | some b => rw [h] at hr; simpa using hr
      obtain ⟨w₂, u', v', g', rl, huv⟩ := loopT_run m t ht (c + 3)
        ((gadBits (ones r) (ones s) c).reverse ++ acc) g₁ w₁
      have e2 : (loopT (c + 3) t).2.reverse ++ ((gadBits (ones r) (ones s) c).reverse ++ acc) =
          (gadBits (ones r) (ones s) c ++ (loopT (c + 3) t).2).reverse ++ acc := by
        simp [List.reverse_append, List.append_assoc]
      rw [e2] at rl
      rw [loopT_cons h₁ h₂]
      refine ⟨w₂, u', v', g', ((lift m re).trans rl).mono ?_, by omega⟩
      have hg := gadBits_length_le (ones r) (ones s) c
      have hb := bnd_step c (ones r) (ones s) t.length acc.length _ hg
      simp only [List.length_append, List.length_reverse]
      rw [← hlt]
      convert hb using 2
termination_by r.length
decreasing_by omega

-- The vertex counter and the gadget bits that phase 1 leaves on an input `x`.
private def res (x : List Bool) : ℕ × List Bool :=
  match (x ++ [true]).dropWhile id with
  | [] => (ones (x ++ [true]), [])
  | _ :: r => loopT (ones (x ++ [true])) r

private theorem bnd_mono {c c' L L' A : ℕ} (hc : c ≤ c') (hL : L ≤ L') :
    bnd c L A ≤ bnd c' L' A := by
  unfold bnd
  gcongr

private theorem phase1_run (m : ℕ) (x : List Bool) (w : Bool) :
    ∃ w' u v g, RunLe (aprog m) (x.length + 3 + bnd (x.length + 1) (x.length + 1) 0)
      ⟨some (.old .rdN), w, cfg (x ++ [true]) 0 0 0 [] [] [] []⟩
      ⟨some (.old .done), w', cfg [] (res x).1 u v [] (res x).2.reverse [] g⟩ ∧
      u + v ≤ x.length + 1 := by
  have hyl : (x ++ [true]).length = x.length + 1 := by simp
  obtain ⟨w₁, r₁⟩ := rdN_run (ones (x ++ [true])) ((x ++ [true]).dropWhile id)
    (ends_dropWhile _) w
  rw [← ones_split (x ++ [true])] at r₁
  have hlen := length_split (x ++ [true])
  have hsplit := ones_split (x ++ [true])
  unfold res
  cases h : (x ++ [true]).dropWhile id with
  | nil =>
    rw [h] at r₁
    have r₂ := pop_fail .popN .top rfl (ones (x ++ [true])) 0 0 [] [] [] [] w₁
    refine ⟨false, 0, 0, [], ((lift m (r₁.le le_rfl)).trans (lift m (r₂.le le_rfl))).mono ?_,
      by omega⟩
    rw [h, List.length_nil] at hlen
    have := bnd_mono (A := 0) (Nat.zero_le (x.length + 1)) (Nat.zero_le (x.length + 1))
    simp only [bnd] at this ⊢
    omega
  | cons b r =>
    rw [h] at r₁
    have r₂ := pop_step .popN .top rfl (b :: r) (ones (x ++ [true])) 0 0 [] [] [] [] w₁ b r rfl
    have hb := head_false h
    subst hb
    rw [h] at hsplit
    have hr : r.getLast? = some true := by
      have e : x ++ [true] = (List.replicate (ones (x ++ [true])) true ++ [false]) ++ r := by
        conv_lhs => rw [hsplit]
        simp
      have hl : (x ++ [true]).getLast? = some true := List.getLast?_concat
      rw [e, List.getLast?_append, List.getLast?_concat] at hl
      cases h' : r.getLast? with
      | none => rw [h'] at hl; simp at hl
      | some b => rw [h'] at hl; simpa using hl
    obtain ⟨w₃, u, v, g, r₃, huv⟩ := loopT_run m r hr (ones (x ++ [true])) [] [] true
    rw [List.append_nil] at r₃
    rw [h, List.length_cons] at hlen
    refine ⟨w₃, u, v, g, (((lift m (r₁.le le_rfl)).trans (lift m (r₂.le le_rfl))).trans r₃).mono ?_,
      by omega⟩
    have := bnd_mono (A := 0) (show ones (x ++ [true]) ≤ x.length + 1 by omega)
      (show r.length ≤ x.length + 1 by omega)
    simp only [List.length_nil] at this ⊢
    omega

-- The output of the transducer on an input `x`.
private def outK (m : ℕ) (x : List Bool) : List Bool :=
  delimit (Computability.encodeNat ((res x).1 + m)) ++
    delimit ((res x).2 ++ bitEncode (apexEdges (res x).1 m)) ++ Computability.encodeNat (m + 3)

-- The step bound of the transducer on an input `x`.
private def tb (m : ℕ) (x : List Bool) : ℕ :=
  2 * x.length + 3 + (x.length + 3 + bnd (x.length + 1) (x.length + 1) 0) +
    (x.length + 1 + 4 + ob (res x).1 m +
      (4 * ((res x).2.length + (bitEncode (apexEdges (res x).1 m)).length) +
        720 * ((res x).1 + m) + 410))

private theorem start_run (m : ℕ) (x : List Bool) :
    ∃ w T, RunLe (aprog m) (tb m x) ⟨some .a1, false, cfg x 0 0 0 [] [] [] []⟩
      ⟨some .halt, w, T⟩ ∧ T (.ss .O) = outK m x := by
  obtain ⟨w₀, r₀⟩ := phase0_run m x
  obtain ⟨w₁, u, v, g, r₁, huv⟩ := phase1_run m x w₀
  obtain ⟨w₂, T, r₂, hT⟩ := phase2_run m (res x).1 u v (res x).2.reverse g w₁
  refine ⟨w₂, T, ((r₀.trans r₁).trans r₂).mono ?_, ?_⟩
  · simp only [tb, List.length_reverse]
    omega
  · rw [hT, List.reverse_reverse]
    rfl

/-! #### Step bounds -/

private theorem loopT_le (c : ℕ) (r : List Bool) :
    (loopT c r).1 ≤ c + 3 * r.length ∧
      (loopT c r).2.length ≤ 40 * r.length * (c + 4 * r.length + 3) := by
  cases h₁ : r.dropWhile id with
  | nil => rw [loopT_nil₁ h₁]; simp
  | cons b s =>
    cases h₂ : s.dropWhile id with
    | nil => rw [loopT_nil₂ h₁ h₂]; simp
    | cons b' t =>
      have hlt : t.length + ones r + ones s + 2 = r.length := by
        rw [length_split r, h₁, List.length_cons, length_split s, h₂, List.length_cons]; omega
      obtain ⟨ih1, ih2⟩ := loopT_le (c + 3) t
      rw [loopT_cons h₁ h₂]
      have hg := gadBits_length_le (ones r) (ones s) c
      refine ⟨by dsimp only; omega, ?_⟩
      dsimp only
      rw [List.length_append, ← hlt]
      nlinarith
termination_by r.length
decreasing_by omega

private theorem res_le (x : List Bool) :
    (res x).1 ≤ 4 * (x.length + 1) ∧
      (res x).2.length ≤ 40 * (x.length + 1) * (5 * (x.length + 1) + 3) := by
  have hlen := length_split (x ++ [true])
  rw [List.length_append, List.length_singleton] at hlen
  unfold res
  cases h : (x ++ [true]).dropWhile id with
  | nil =>
    rw [h, List.length_nil] at hlen
    dsimp only
    constructor
    · omega
    · simp
  | cons b r =>
    rw [h, List.length_cons] at hlen
    dsimp only
    obtain ⟨h1, h2⟩ := loopT_le (ones (x ++ [true])) r
    refine ⟨by omega, h2.trans ?_⟩
    have hr : r.length ≤ x.length + 1 := by omega
    have hc : ones (x ++ [true]) ≤ x.length + 1 := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hr)
      (show ones (x ++ [true]) + 4 * r.length + 3 ≤ 5 * (x.length + 1) + 3 by omega)
    exact this

private theorem ob_le : ∀ (j c : ℕ), ob c j ≤ j * (2900 * (c + j) ^ 2 + 812 * (c + j) + 6) + 1
  | 0, c => by simp [ob]
  | j + 1, c => by
    have ih := ob_le j (c + 1)
    rw [show c + 1 + j = c + (j + 1) by omega] at ih
    simp only [ob]
    have h1 : c * (1450 * (c + c) + 810) = 2900 * c ^ 2 + 810 * c := by ring
    have h2 : 2900 * c ^ 2 ≤ 2900 * (c + (j + 1)) ^ 2 := by gcongr; omega
    nlinarith

private theorem row_bits_le (a : ℕ) :
    ∀ v, (bitEncode (row a v)).length ≤ v * (4 * a + 2 * v + 3)
  | 0 => by simp [row]; rfl
  | v + 1 => by
    have ih := row_bits_le a v
    rw [row, bitEncode_cons, List.length_append]
    have := pairBits_length_le a v
    nlinarith

private theorem apex_bits_le :
    ∀ (j c : ℕ), (bitEncode (apexEdges c j)).length ≤ j * ((c + j) * (6 * (c + j) + 3))
  | 0, c => by simp [apexEdges]; rfl
  | j + 1, c => by
    have ih := apex_bits_le j (c + 1)
    rw [show c + 1 + j = c + (j + 1) by omega] at ih
    rw [apexEdges, bitEncode_append, List.length_append]
    have hr := row_bits_le c c
    have h2 : c * (4 * c + 2 * c + 3) ≤ (c + (j + 1)) * (6 * (c + (j + 1)) + 3) := by
      apply Nat.mul_le_mul <;> omega
    nlinarith

private theorem tb_le (m : ℕ) (x : List Bool) :
    tb m x ≤ 1000000 * (m + 4) ^ 3 * (x.length + 2) ^ 3 := by
  unfold tb
  obtain ⟨hC, hA⟩ := res_le x
  set n := x.length with hn_def
  set C := (res x).1 with hC_def
  set A := (res x).2.length with hA_def
  set E := (m + 4) * (n + 2) with hE
  have hE8 : 8 ≤ E := by
    have : 4 * 2 ≤ (m + 4) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hD : C + m ≤ E := by
    have : (m + 4) * (n + 2) = m * n + 2 * m + 4 * n + 8 := by ring
    omega
  have hm : m ≤ E := by omega
  have hn : n + 2 ≤ E := by
    have : 1 * (n + 2) ≤ (m + 4) * (n + 2) := Nat.mul_le_mul (by omega) le_rfl
    omega
  have hE2 : 8 * E ^ 2 ≤ E ^ 3 := by
    have : 8 * E ^ 2 ≤ E * E ^ 2 := Nat.mul_le_mul_right _ hE8
    simpa [pow_succ, mul_comm, mul_assoc] using this
  have hE1 : 8 * E ≤ E ^ 2 := by
    have : 8 * E ≤ E * E := Nat.mul_le_mul_right _ hE8
    simpa [sq] using this
  have h1 : ob C m ≤ 2900 * E ^ 3 + 812 * E ^ 2 + 6 * E + 1 := by
    have h := ob_le m C
    have h' : m * (2900 * (C + m) ^ 2 + 812 * (C + m) + 6) ≤ E * (2900 * E ^ 2 + 812 * E + 6) :=
      Nat.mul_le_mul hm (by gcongr)
    have e : E * (2900 * E ^ 2 + 812 * E + 6) = 2900 * E ^ 3 + 812 * E ^ 2 + 6 * E := by ring
    omega
  have h2 : (bitEncode (apexEdges C m)).length ≤ 6 * E ^ 3 + 3 * E ^ 2 := by
    have h := apex_bits_le m C
    have h' : m * ((C + m) * (6 * (C + m) + 3)) ≤ E * (E * (6 * E + 3)) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul hD (by omega))
    have e : E * (E * (6 * E + 3)) = 6 * E ^ 3 + 3 * E ^ 2 := by ring
    omega
  have h3 : A ≤ 200 * E ^ 2 := by
    have h' : 40 * (n + 1) * (5 * (n + 1) + 3) ≤ 200 * (n + 2) ^ 2 := by nlinarith
    have h'' : (n + 2) ^ 2 ≤ E ^ 2 := by gcongr
    omega
  have h4 : bnd (n + 1) (n + 1) 0 ≤ 200000 * E ^ 2 + 1000 := by
    have e : bnd (n + 1) (n + 1) 0 = 40000 * (5 * n + 9) * (n + 2) + 1000 := by unfold bnd; ring
    have h' : 40000 * (5 * n + 9) * (n + 2) ≤ 200000 * (n + 2) ^ 2 := by nlinarith
    have h'' : (n + 2) ^ 2 ≤ E ^ 2 := by gcongr
    rw [e]; linarith
  have hE3 : 1000000 * (m + 4) ^ 3 * (n + 2) ^ 3 = 1000000 * E ^ 3 := by rw [hE]; ring
  rw [hE3]
  omega

/-! #### Polynomial time -/

private noncomputable instance : Fintype ALab := Fintype.ofList
  ([.a1, .a2, .a3, .c1, .c2, .init, .outer, .cpA, .cpB, .inner, .fr, .incr, .f1, .f2, .f3, .f4,
      .halt] ++
    (Finset.univ : Finset Lab).toList.map .old ++
    ([.lo, .hi, .fin] : List ASite).map .cp1 ++ ([.lo, .hi, .fin] : List ASite).map .cp2 ++
    (([.lo, .hi, .fin] : List ASite).flatMap fun s =>
      (Finset.univ : Finset UnaryNat.Lab).toList.map (.un s)))
  (by
    intro l
    rcases l with l | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | s | s | ⟨s, l⟩ | _ | _ | _ | _ |
      _ | _ | _ <;> (try cases s) <;> simp)

-- The transducer as a host component.
private noncomputable abbrev compK (m : ℕ) : Host.Comp where
  K := K
  Γ := Γ
  L := ALab
  prog := aprog m
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

private theorem isPolyTime_outK (m : ℕ) : ComplexityTheory.IsPolyTime (outK m) := by
  apply Host.isPolyTime_reduction (c := compK m) (cX := K.own .inp) (cO := K.ss .O)
    (gX := id) (start := ALab.a1) (done := ALab.halt) (Equiv.refl Bool) (outK m)
    (Polynomial.C (1000000 * (m + 4) ^ 3) * (Polynomial.X + 2) ^ 3) rfl
  intro x
  obtain ⟨w, T, r, hT⟩ := start_run m x
  refine ⟨w, T, ?_, ?_⟩
  · rw [init_eq]
    refine r.mono ((tb_le m x).trans (le_of_eq ?_))
    simp
  · change T (.ss .O) = (outK m x).map id
    simpa using hT

/-! #### The output on graph encodings -/

private theorem loopT_edgeBits :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ),
      loopT c (edgeBits es ++ [true]) = (c + 3 * es.length, bitEncode (gad c es))
  | [], c => by
    rw [loopT_nil₁ (by rfl)]
    rfl
  | (u, v) :: es, c => by
    have hx : edgeBits ((u, v) :: es) ++ [true] =
        List.replicate u true ++ false ::
          (List.replicate v true ++ false :: (edgeBits es ++ [true])) := by
      simp [edgeBits, List.append_assoc]
    rw [hx, loopT_cons (dropWhile_unary _ _) (dropWhile_unary _ _), loopT_edgeBits es (c + 3),
      ones_unary, ones_unary]
    simp only [gad, bitEncode_append, bitEncode_gadget, List.length_cons]
    congr 1
    omega

private theorem outK_encodeE (m n : ℕ) (es : List (ℕ × ℕ)) :
    outK m (encodeE n es) = bitEncode (targetK n es m) := by
  have hy : encodeE n es ++ [true] =
      List.replicate n true ++ false :: (edgeBits es ++ [true]) := by
    rw [encodeE_eq]; simp
  have hres : res (encodeE n es) = (n + 3 * es.length, bitEncode (gad n es)) := by
    unfold res
    rw [hy, dropWhile_unary, ones_unary]
    exact loopT_edgeBits es n
  rw [outK, hres]
  unfold targetK
  rw [show bitEncode ((n + 3 * es.length + m, gad n es ++ apexEdges (n + 3 * es.length) m,
      m + 3) : GraphColoringInstance) =
    delimit (bitEncode (n + 3 * es.length + m)) ++
      (delimit (bitEncode (gad n es ++ apexEdges (n + 3 * es.length) m)) ++
        bitEncode (m + 3)) from rfl]
  simp only [BinaryNatEncoding.bitEncode_nat, bitEncode_append, List.append_assoc]

/-! #### The reduction -/

private theorem satDec_polyManyOneRed (m : ℕ) :
    PolyManyOneRed Cslib.CookLevin.satDec (fixedKColorabilityDec (m + 3)) :=
  ⟨outK m ∘ reduceCol, ComplexityTheory.IsPolyTime.comp isPolyTime_reduceCol (isPolyTime_outK m),
    fun x => by
      rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
      obtain ⟨n, es, h, hb⟩ := reduceCol_range x
      rw [h, outK_encodeE]
      exact (fixedKColorabilityDec_targetK hb m).symm⟩

end Transducer

/-- **3-COLOR reduces to GRAPH K-COLORABILITY for every fixed `K ≥ 4`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Garey, Johnson and
Stockmeyer (1976); Karp (1972). -/
public theorem col3Dec_polyManyOneRed_fixedKColorability (k : ℕ) (_hk : 4 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.col3Dec (fixedKColorabilityDec k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact (Cslib.Complexity.CookLevin.Hardness.satDec_npHard col3Dec col3Dec_mem_NP).trans
    (satDec_polyManyOneRed m)

end MetaMathlibExt.Complexity.NPComplete.FixedKColorability
