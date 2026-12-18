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

end Transducer

end MetaMathlibExt.Complexity.NPComplete.FixedKColorability
