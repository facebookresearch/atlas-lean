/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.CompletePatternCallContext
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestFixedPatternRoot
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestFixedPatternPolynomial

@[expose] public section

/-! # A returning lazy-enumeration leaf with a real fixed-pattern search -/

namespace Cslib.Complexity.CompletePatternCall

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PermutationConsensus.ClosestSearch
open PermutationOrbitMinimum (table unary)
open PermutationPatternShape.Wiring
open CompletePatternCallContext (Field context fields rootFields)

abbrev RK := ClosestFixedPatternRoot.K
abbrev HK := DepthFirst.Stack ClosestPartialLabels.K
abbrev HL := Option (DepthFirst.Label ClosestPartialLabels.Lab)

/- Four preserved input ports and the private workspaces of the called machines. -/
inductive K | context | row | marker | degree | temp
  | parser (k : CompletePatternCallContext.K) | leaf (k : CompletePatternLeaf.K)
  | root (k : RK) | search (k : HK)
  deriving DecidableEq, Fintype

/- The two verdict labels are the only well-formed endpoints. -/
inductive Lab
  | parse (l : CompletePatternCallContext.Lab) | enter | leaf (l : CompletePatternLeaf.Lab)
  | copy (degree : Bool) | restore (degree : Bool) | root (l : ClosestFixedPatternRoot.Lab)
  | cleanRoot (proceed : Bool) | startSearch | search (l : HL) | answer | done (answer : Bool)
  deriving DecidableEq, Fintype

def packField : Field → ClosestPatternContext.K
  | .targets => .targets
  | .marker => .marker
  | .real => .realDegree
  | .ambient => .ambientDegree
  | .radius => .radius

abbrev pending : K := .search .pending
abbrev output : K := .search .output
abbrev rootOutput : RK := .prefix .output

def parseKey : CompletePatternCallContext.K → K
  | .source => .context
  | .field f => .root (.pack (packField f))
  | j => .parser j

def parseEmb : SEmb (fun _ : CompletePatternCallContext.K => Bool) (fun _ : K => Bool) :=
  base parseKey (by
    intro i j h
    cases i <;> cases j
    case field.field f g => cases f <;> cases g <;> simp_all [parseKey, packField]
    all_goals simp_all [parseKey])

def leafKey : CompletePatternLeaf.K → K
  | .row => .row
  | .degree => .degree
  | .radius => .root (.pack .radius)
  | j => .leaf j

def leafEmb : SEmb (fun _ : CompletePatternLeaf.K => Bool) (fun _ : K => Bool) :=
  base leafKey (by intro i j h; cases i <;> cases j <;> simp_all [leafKey])

def rootEmb : SEmb (fun _ : RK => Bool) (fun _ : K => Bool) :=
  rekey (base .root (fun _ _ => K.root.inj)) rootOutput pending (by intro; simp [base])

def searchEmb : SEmb (fun _ : HK => Bool) (fun _ : K => Bool) :=
  base .search (fun _ _ => K.search.inj)

def parseLabel : CompletePatternCallContext.Lab → Lab
  | .done => .enter
  | .bad => .done false
  | l => .parse l

def leafLabel : CompletePatternLeaf.Lab → Lab
  | .eligible => .copy false
  | .reject => .cleanRoot false
  | l => .leaf l

def rootLabel : ClosestFixedPatternRoot.Lab → Lab
  | .done => .cleanRoot true
  | .bad => .cleanRoot false
  | l => .root l

def searchLabel : HL → Lab
  | none => .answer
  | some l => .search (some l)

noncomputable def rootKeys : List K := (Finset.univ.toList : List RK).map .root

private theorem rootKeys_nodup : rootKeys.Nodup :=
  (Finset.nodup_toList _).map fun _ _ h => K.root.inj h

private theorem mem_rootKeys (j : K) : j ∈ rootKeys ↔ ∃ k, j = .root k := by
  simp [rootKeys, eq_comm]

def copySource (degree : Bool) : K := if degree then .degree else .row
def copyDest (degree : Bool) : K :=
  if degree then .root (.pack .slots) else .root (.pack .pattern)
def afterCopy (degree : Bool) : Lab :=
  if degree then .root (.repeat .copyFuel) else .copy true

/- The root output is wired directly into the returning search's pending stack. -/
noncomputable def prog (block : Bool) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .parse l => mapS parseEmb parseLabel (CompletePatternCallContext.prog l)
  | .enter => .load (fun _ => false) (.goto fun _ => .leaf (.validate .init))
  | .leaf l => mapS leafEmb leafLabel (CompletePatternLeaf.prog block l)
  | .copy b => moveB (copySource b) .temp some id (.copy b) (.restore b)
  | .restore b => splitB .temp (copySource b) (copyDest b) some id id (.restore b) (afterCopy b)
  | .root l => mapS rootEmb rootLabel (ClosestFixedPatternRoot.prog l)
  | .cleanRoot b => cleanS rootKeys (.cleanRoot b) (if b then .startSearch else .done false)
  | .startSearch => .load (fun _ => false) (.goto fun _ => .search (some .next))
  | .search l => mapS searchEmb searchLabel (ClosestPartialLabels.callable l)
  | .answer => .pop output (fun _ o => o.getD false) <| .branch id
      (.load (fun _ => false) (.goto fun _ => .done true))
      (.load (fun _ => false) (.goto fun _ => .done false))
  | .done _ => .halt

private theorem embeds_parse (b : Bool) :
    Embeds parseEmb parseLabel CompletePatternCallContext.prog (prog b) := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | copy | back | split => exact .inl rfl

private theorem embeds_leaf (b : Bool) :
    Embeds leafEmb leafLabel (CompletePatternLeaf.prog b) (prog b) := by
  intro l
  cases l with
  | eligible | reject => exact .inr rfl
  | validate | check => exact .inl rfl

private theorem embeds_root (b : Bool) :
    Embeds rootEmb rootLabel ClosestFixedPatternRoot.prog (prog b) := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | «repeat» | child | turn | pack | «prefix» => exact .inl rfl

private theorem embeds_search (b : Bool) :
    Embeds searchEmb searchLabel ClosestPartialLabels.callable (prog b) := by
  intro l
  cases l with
  | none => exact .inr rfl
  | some l => exact .inl rfl

/- The four original words, preserved even when the leaf rejects. -/
def boundary (k : ℕ) (ctx row : List Bool) : K → List Bool
  | .context => ctx
  | .row => row
  | .marker => encodeNat k
  | .degree => unary k
  | _ => []

def st (k : ℕ) (ctx row : List Bool) (R : RK → List Bool) (H : HK → List Bool) :
    K → List Bool
  | .root j => R j
  | .search j => H j
  | j => boundary k ctx row j

def prepared (D : Field → List Bool) (row degree : List Bool) :
    ClosestPatternContext.Fields :=
  ⟨row, D .targets, D .marker, D .real, degree, D .ambient, D .radius⟩

def rootInit (D : Field → List Bool) (row degree : List Bool) : RK → List Bool :=
  ClosestFixedPatternRoot.initial (prepared D row degree) []

private theorem parse_run (b : Bool) (D : Field → List Bool) (k : ℕ) (row : List Bool) (v : Bool) :
    ∃ u, RunLe (prog b) (3 * (CompletePatternCallContext.bits D).length + 7)
      ⟨some (.parse .copy), v, boundary k (CompletePatternCallContext.bits D) row⟩
      ⟨some .enter, u,
        st k (CompletePatternCallContext.bits D) row (rootInit D [] []) (fun _ => [])⟩ := by
  let x := CompletePatternCallContext.bits D
  let T := st k x row (rootInit D [] []) (fun _ => [])
  obtain ⟨u, hr⟩ := CompletePatternCallContext.run D v
  have ha : Agree parseEmb (CompletePatternCallContext.st x [] (fun _ => []))
      (boundary k x row) := by
    intro j
    cases j with
    | source => exact (List.map_id _).symm
    | scan | temp => rfl
    | field f => cases f <;> rfl
  have ht : Agree parseEmb (CompletePatternCallContext.st x [] D) T := by
    intro j
    cases j with
    | source => exact (List.map_id _).symm
    | scan | temp => rfl
    | field f => cases f <;> exact (List.map_id _).symm
  have hf : Frame parseEmb (boundary k x row) T := by
    intro j hj
    cases j with
    | root j => cases j with
      | pack j => cases j with
        | targets => exact False.elim (hj (.field .targets) rfl)
        | marker => exact False.elim (hj (.field .marker) rfl)
        | realDegree => exact False.elim (hj (.field .real) rfl)
        | ambientDegree => exact False.elim (hj (.field .ambient) rfl)
        | radius => exact False.elim (hj (.field .radius) rfl)
        | pattern | slots | rev | output => rfl
      | «repeat» t => rfl
      | child t => cases t <;> rfl
      | «prefix» t => cases t <;> rfl
    | context | row | marker | degree | temp | parser | leaf | search => rfl
  exact ⟨u, ClosestValidityTools.embed_to (embeds_parse b) hr ha ht hf⟩

private theorem leaf_run {k : ℕ} (xs : List (Fin k)) (hl : xs.length = k)
    (D : Field → List Bool) (rad : ℕ) (hD : D .radius = unary rad) (b v : Bool) :
    let x := CompletePatternCallContext.bits D
    let row := bitEncode (xs.map Fin.val)
    let S := st k x row (rootInit D [] []) (fun _ => [])
    RunLe (prog b) (1 + CompletePatternLeaf.time b k row.length rad)
      ⟨some .enter, v, S⟩
      ⟨some (leafLabel (CompletePatternLeaf.exit (CompletePatternLeaf.verdict xs b rad))),
        false, S⟩ := by
  let row := bitEncode (xs.map Fin.val)
  let S := st k (CompletePatternCallContext.bits D) row (rootInit D [] []) (fun _ => [])
  have h₀ : Run (prog b) 1 ⟨some .enter, v, S⟩ ⟨some (.leaf (.validate .init)), false, S⟩ :=
    Run.single rfl
  have hA : Agree leafEmb (CompletePatternLeaf.boundary row k rad) S := by
    intro j
    cases j with
    | row | degree => exact (List.map_id _).symm
    | radius => exact hD.trans (List.map_id _).symm
    | validate | check => rfl
  exact (h₀.le le_rfl).trans (CompletePatternLeaf.run_embedded (embeds_leaf b) xs hl rad false S hA)

private theorem copy_one (b degree : Bool) (k : ℕ) (x row : List Bool)
    (D : Field → List Bool) (v : Bool) :
    let old := if degree then rootInit D row [] else rootInit D [] []
    let dest := if degree then rootInit D row (unary k) else rootInit D row []
    let N := if degree then k else row.length
    RunLe (prog b) (2 * N + 2)
      ⟨some (.copy degree), v, st k x row old (fun _ => [])⟩
      ⟨some (afterCopy degree), false, st k x row dest (fun _ => [])⟩ := by
  cases degree
  · let S := st k x row (rootInit D [] []) (fun _ => [])
    have h := ClosestValidityTools.copy_run (M := prog b) (a := .row)
      (b := .root (.pack .pattern)) (t := .temp) (first := .copy false)
      (second := .restore false) (next := .copy true)
      rfl rfl (by decide) (by decide) (by decide) S v rfl
    have he : update S (.root (.pack .pattern)) (S .row ++ S (.root (.pack .pattern))) =
        st k x row (rootInit D row []) (fun _ => []) := by
      funext j
      cases j with
      | root j => cases j with
        | pack j => cases j <;> simp [S, st, boundary, rootInit, prepared,
            ClosestFixedPatternRoot.initial, ClosestFixedPatternRoot.st,
            ClosestPatternContext.initial]
        | «repeat» => rfl
        | child j => cases j <;> rfl
        | «prefix» j => cases j <;> rfl
      | context | row | marker | degree | temp | parser | leaf | search => rfl
    rw [he] at h
    exact h
  · let S := st k x row (rootInit D row []) (fun _ => [])
    have h := ClosestValidityTools.copy_run (M := prog b) (a := .degree)
      (b := .root (.pack .slots)) (t := .temp) (first := .copy true)
      (second := .restore true) (next := .root (.repeat .copyFuel))
      rfl rfl (by decide) (by decide) (by decide) S v rfl
    have he : update S (.root (.pack .slots)) (S .degree ++ S (.root (.pack .slots))) =
        st k x row (rootInit D row (unary k)) (fun _ => []) := by
      funext j
      cases j with
      | root j => cases j with
        | pack j => cases j <;> simp [S, st, boundary, rootInit, prepared,
            ClosestFixedPatternRoot.initial, ClosestFixedPatternRoot.st,
            ClosestPatternContext.initial]
        | «repeat» => rfl
        | child j => cases j <;> rfl
        | «prefix» j => cases j <;> rfl
      | context | row | marker | degree | temp | parser | leaf | search => rfl
    rw [he, show (S .degree).length = k from List.length_replicate] at h
    exact h

private theorem clean_root (b proceed : Bool) (k : ℕ) (x row : List Bool)
    (R : RK → List Bool) (H : HK → List Bool) (B : ℕ) (v : Bool)
    (hB : ∀ j, (R j).length ≤ B) :
    RunLe (prog b) (B + 1) ⟨some (.cleanRoot proceed), v, st k x row R H⟩
      ⟨some (if proceed then .startSearch else .done false), false,
        st k x row (fun _ => []) H⟩ := by
  let S := st k x row R H
  have h := clean_run (M := prog b) (self := .cleanRoot proceed) rfl rootKeys_nodup B v S (by
    intro j hj
    obtain ⟨j, rfl⟩ := (mem_rootKeys j).mp hj
    exact hB j)
  have he : (fun j => if j ∈ rootKeys then [] else S j) = st k x row (fun _ => []) H := by
    funext j
    cases j <;> simp [S, st, mem_rootKeys]
  rwa [he] at h

private theorem boundary_st (k : ℕ) (x row : List Bool) :
    st k x row (fun _ => []) (fun _ => []) = boundary k x row := by
  funext j
  cases j <;> rfl

/- The root writer's standalone machine, used only to bound cleanup of its returned scratch. -/
def rootMachine : FinTM2 where
  K := RK
  k₀ := rootOutput
  k₁ := rootOutput
  Γ := fun _ => Bool
  Λ := ClosestFixedPatternRoot.Lab
  main := .repeat .copyFuel
  σ := Bool
  initialState := false
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := ClosestFixedPatternRoot.prog

private theorem root_init_length (F : ClosestPatternContext.Fields) (j : RK) :
    (ClosestFixedPatternRoot.initial F [] j).length ≤ ClosestPatternContext.size F := by
  cases j with
  | pack j => cases j <;> simp [ClosestFixedPatternRoot.initial, ClosestFixedPatternRoot.st,
      ClosestPatternContext.initial, ClosestPatternContext.size] <;> omega
  | «repeat» j => simp [ClosestFixedPatternRoot.initial, ClosestFixedPatternRoot.st]
  | child j => cases j <;> simp [ClosestFixedPatternRoot.initial, ClosestFixedPatternRoot.st]
  | «prefix» j => cases j <;> simp [ClosestFixedPatternRoot.initial, ClosestFixedPatternRoot.st,
      ClosestPrefixFrames.st]

private theorem root_run (b : Bool) (k : ℕ) (x row : List Bool) (D : Field → List Bool) :
    let F := prepared D row (unary k)
    ∃ u R, RunLe (prog b) (ClosestFixedPatternRoot.time F k)
      ⟨some (.root (.repeat .copyFuel)), false, st k x row (rootInit D row (unary k)) (fun _ => [])⟩
      ⟨some (.cleanRoot true), u,
        st k x row (update R rootOutput [])
          (update (fun _ => []) .pending (ClosestFixedPatternRoot.root F k))⟩ ∧
      ∀ j, ((update R rootOutput []) j).length ≤ ClosestPatternContext.size F +
        MetaMathlibExt.TM2Composition.pushBound rootMachine * ClosestFixedPatternRoot.time F k := by
  let F := prepared D row (unary k)
  let S := st k x row (rootInit D row (unary k)) (fun _ => [])
  obtain ⟨u, R, hr, ho⟩ := ClosestFixedPatternRoot.run F k rfl [] false
  rw [List.append_nil] at ho
  let T := st k x row (update R rootOutput [])
    (update (fun _ => []) .pending (ClosestFixedPatternRoot.root F k))
  have hs : Agree rootEmb (ClosestFixedPatternRoot.initial F []) S := by
    intro j
    by_cases h : j = rootOutput
    · subst j; rfl
    · simp [rootEmb, rekey, base, S, st, rootInit, F, h]
  have ht : Agree rootEmb R T := by
    intro j
    by_cases h : j = rootOutput
    · subst j
      simpa [rootEmb, rekey, base, T, st] using ho.symm
    · simp [rootEmb, rekey, base, T, st, h]
  have hf : Frame rootEmb S T := by
    intro j hj
    cases j with
    | root j =>
      by_cases h : j = rootOutput
      · subst j; rfl
      · exact False.elim (hj j (by simp [rootEmb, rekey, base, h]))
    | search j => cases j with
      | pending => exact False.elim (hj rootOutput rfl)
      | scratch | output | comp => rfl
    | context | row | marker | degree | temp | parser | leaf => rfl
  refine ⟨u, R, ClosestValidityTools.embed_to (embeds_root b) hr hs ht hf, ?_⟩
  intro j
  obtain ⟨t, ht, hrun⟩ := hr
  have hLen := Host.stk_length_le rootMachine (N := ClosestPatternContext.size F)
    (l := .repeat .copyFuel) (l' := .done) (root_init_length F) hrun j
  by_cases h : j = rootOutput
  · simp [h]
  · rw [update_of_ne h]
    exact hLen.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)

/- The actual emitted root is exactly the singleton canonical pending list. -/
theorem root_exact {n k : ℕ} (a : Equiv.Perm (Fin k)) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) :
    ClosestFixedPatternRoot.root (rootFields a rad qs) k =
      ClosestPartialLabels.preparedRoot a rad qs := by
  have hSlots : packedSlots (fun _ : Fin k => (none : Option (Fin n))) = List.replicate k n := by
    apply List.ext_getElem (by simp [packedSlots])
    intro i hi hj
    simp [packedSlots]
  have hRep (t : ℕ) : RepeatDelimited.bits (bitEncode n) t = bitEncode (List.replicate t n) := by
    induction t with
    | zero => rfl
    | succ k ih =>
      rw [RepeatDelimited.bits_succ, ih, List.replicate_succ]
      rfl
  simp only [ClosestFixedPatternRoot.root, ClosestFixedPatternRoot.body,
    ClosestPartialLabels.preparedRoot, DepthFirst.frames_cons, DepthFirst.frames_nil,
    List.append_nil,
    ClosestPartialLabels.wireNode, CompletePatternCallContext.rootFields_bits, hSlots]
  change delimit (ClosestPartialLabels.context a rad qs ++
    (delimit (RepeatDelimited.bits (bitEncode n) k) ++ unary k)) = _
  rw [hRep k, List.append_assoc]

private theorem finish_search {n k : ℕ} (a : Equiv.Perm (Fin k)) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad)
    (b : Bool) (x row : List Bool) :
    let H := update (fun _ => []) (.pending : HK) (ClosestPartialLabels.preparedRoot a rad qs)
    let ans := finitePatternSearch a rad qs k (fun _ => none)
    RunLe (prog b) (ClosestPartialLabels.hostCoefficient *
        (ClosestPartialLabels.wireSize a rad qs + 1)^10 *
          (8 * rad^2 + 1)^k + 2)
      ⟨some .startSearch, false, st k x row (fun _ => []) H⟩
      ⟨some (.done ans), false, boundary k x row⟩ := by
  let H := update (fun _ => []) (.pending : HK) (ClosestPartialLabels.preparedRoot a rad qs)
  let ans := finitePatternSearch a rad qs k (fun _ => none)
  let S := st k x row (fun _ => []) H
  let O := update (fun _ => []) (.output : HK) [ans]
  let T := st k x row (fun _ => []) O
  have h₀ : Run (prog b) 1 ⟨some .startSearch, false, S⟩
      ⟨some (.search (some .next)), false, S⟩ := Run.single rfl
  have hI : (initList ClosestPartialLabels.component.machine
      (ClosestPartialLabels.preparedRoot a rad qs)).stk = H := by
    erw [Host.initList_eq]
    rfl
  have hS : Agree searchEmb (initList ClosestPartialLabels.component.machine
      (ClosestPartialLabels.preparedRoot a rad qs)).stk S := by
    rw [hI]
    exact fun _ => (List.map_id _).symm
  obtain ⟨U, hr, ha, hf⟩ := ClosestPartialLabels.run_prepared_return_embedded searchEmb searchLabel
    (embeds_search b) a rad qs hk hqs S hS
  have hu : U = T := by
    funext j
    cases j with
    | search j => simpa [searchEmb, base, T, st, O, ans] using ha j
    | context | row | marker | degree | temp | parser | leaf | root =>
      exact hf _ (fun _ h => nomatch h)
  rw [hu] at hr
  have hEnd : update T output [] = boundary k x row := by
    funext j
    cases j with
    | search j => cases j <;> rfl
    | context | row | marker | degree | temp | parser | leaf | root => rfl
  have h₂ : Run (prog b) 1 ⟨some .answer, false, T⟩
      ⟨some (.done ans), false, boundary k x row⟩ := by
    apply Run.single
    rw [← hEnd]
    have ho : T output = [ans] := rfl
    cases ha : ans <;> simp [prog, TM2.stepAux, ho, ha]
  refine (((h₀.le le_rfl).trans hr).trans (h₂.le le_rfl)).mono ?_
  omega

/- Positive outcomes are exactly eligible pattern tables whose fixed-pattern search succeeds. -/
def Accepts {n k : ℕ} (xs : List (Fin k)) (b : Bool) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) : Prop :=
  ∃ a : Equiv.Perm (Fin k), List.ofFn a = xs ∧
    PermutationPatternEligibility.eligible b a rad = true ∧
    finitePatternSearch a rad qs k (fun _ => none) = true

/- Boolean specification of the complete pattern call. -/
noncomputable def verdict {n k : ℕ} (xs : List (Fin k)) (b : Bool) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) : Bool :=
  open scoped Classical in decide (Accepts xs b rad qs)

/- The positive verdict is equivalent to a witness with the exact canonical row. -/
theorem verdict_iff {n k : ℕ} (xs : List (Fin k)) (b : Bool) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) : verdict xs b rad qs = true ↔ Accepts xs b rad qs := by
  simp [verdict]

private theorem verdict_no {n k : ℕ} (xs : List (Fin k)) (b : Bool) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) (h : CompletePatternLeaf.verdict xs b rad = false) :
    verdict xs b rad qs = false := by
  have hn : ¬ Accepts xs b rad qs := by
    rintro ⟨a, ha, he, _⟩
    have h' := (CompletePatternLeaf.verdict_eq_true xs b rad).mpr ⟨a, ha, he⟩
    rw [h] at h'
    contradiction
  simp [verdict, hn]

private theorem verdict_yes {n k : ℕ} (xs : List (Fin k)) (b : Bool) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) (a : Equiv.Perm (Fin k)) (ha : List.ofFn a = xs)
    (he : PermutationPatternEligibility.eligible b a rad = true) :
    verdict xs b rad qs = finitePatternSearch a rad qs k (fun _ => none) := by
  apply Bool.eq_iff_iff.mpr
  rw [verdict_iff]
  constructor
  · rintro ⟨p, hp, _, hz⟩
    have hEq : p = a := Equiv.ext fun i => congrFun (List.ofFn_inj.mp (hp.trans ha.symm)) i
    exact hEq ▸ hz
  · exact fun h => ⟨a, ha, he, h⟩

noncomputable def fieldBound (F : ClosestPatternContext.Fields) (k : ℕ) : ℕ :=
  ClosestPatternContext.size F + MetaMathlibExt.TM2Composition.pushBound rootMachine *
    ClosestFixedPatternRoot.time F k

def wireMeasure {n : ℕ} (k rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (row : List Bool) : ℕ :=
  row.length + (bitEncode (qs.map PermutationPaddedDistance.values)).length +
    n.size + n + k + rad + 1

/- Visit-independent local polynomial overhead, plus the verified fixed-pattern search cost. -/
noncomputable def time {n : ℕ} (b : Bool) (k rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (row : List Bool) : ℕ :=
  let D := fields n k rad qs
  let F := prepared D row (unary k)
  3 * (context n k rad qs).length + 7 + (1 + CompletePatternLeaf.time b k row.length rad) +
    (2 * row.length + 2) + (2 * k + 2) + ClosestFixedPatternRoot.time F k + (fieldBound F k + 1) +
    (ClosestPartialLabels.hostCoefficient * (wireMeasure k rad qs row + 1)^10 *
      (8 * rad^2 + 1)^k + 2)

/- Actual bounded leaf call, using the root writer and the returning fixed-pattern host.
The original context, row and both encodings of `k` remain unchanged on both exits. -/
theorem run {n k : ℕ} (xs : List (Fin k)) (hl : xs.length = k) (b : Bool) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad)
    (v : Bool) :
    let row := bitEncode (xs.map Fin.val)
    let x := context n k rad qs
    RunLe (prog b) (time b k rad qs row) ⟨some (.parse .copy), v, boundary k x row⟩
      ⟨some (.done (verdict xs b rad qs)), false, boundary k x row⟩ := by
  let row := bitEncode (xs.map Fin.val)
  let x := context n k rad qs
  let D := fields n k rad qs
  let F := prepared D row (unary k)
  let B := fieldBound F k
  obtain ⟨u, h₁⟩ := parse_run b D k row v
  have h₂ := leaf_run xs hl D rad rfl b u
  have h := h₁.trans h₂
  cases hv : CompletePatternLeaf.verdict xs b rad with
  | false =>
    rw [hv] at h
    have hSize : ClosestPatternContext.size (prepared D [] []) ≤ ClosestPatternContext.size F := by
      simp only [F, prepared, ClosestPatternContext.size, List.length_nil, List.length_replicate]
      omega
    have hB : ∀ j, (rootInit D [] [] j).length ≤ B := fun j =>
      (root_init_length (prepared D [] []) j).trans (hSize.trans (Nat.le_add_right _ _))
    have hc := clean_root b false k x row (rootInit D [] []) (fun _ => []) B false hB
    rw [boundary_st] at hc
    rw [verdict_no xs b rad qs hv]
    refine (h.trans hc).mono ?_
    change 3 * x.length + 7 + (1 + CompletePatternLeaf.time b k row.length rad) + (B + 1) ≤
      3 * x.length + 7 + (1 + CompletePatternLeaf.time b k row.length rad) +
        (2 * row.length + 2) + (2 * k + 2) + ClosestFixedPatternRoot.time F k + (B + 1) + _
    omega
  | true =>
    rw [hv] at h
    obtain ⟨a, ha, he⟩ := (CompletePatternLeaf.verdict_eq_true xs b rad).mp hv
    have hrow : row = table a := CompletePatternLeaf.canonical_table xs a ha
    have hF : F = rootFields a rad qs := by
      dsimp only [F]
      rw [hrow]
      rfl
    have h₃ := copy_one b false k x row D false
    have h₄ := copy_one b true k x row D false
    obtain ⟨w, R, h₅, hR⟩ := root_run b k x row D
    change ∀ j, ((update R rootOutput []) j).length ≤ B at hR
    have hroot : ClosestFixedPatternRoot.root F k = ClosestPartialLabels.preparedRoot a rad qs :=
      hF ▸ root_exact a rad qs
    change RunLe (prog b) (ClosestFixedPatternRoot.time F k) _
      ⟨some (.cleanRoot true), w,
        st k x row (update R rootOutput []) (update (fun _ => []) .pending
          (ClosestFixedPatternRoot.root F k))⟩ at h₅
    rw [hroot] at h₅
    have h₆ := clean_root b true k x row (update R rootOutput [])
      (update (fun _ => []) .pending (ClosestPartialLabels.preparedRoot a rad qs)) B w hR
    have h₇ := finish_search a rad qs hk hqs b x row
    have hw : ClosestPartialLabels.wireSize a rad qs = wireMeasure k rad qs row := by
      unfold ClosestPartialLabels.wireSize wireMeasure
      rw [hrow]
    rw [hw] at h₇
    rw [verdict_yes xs b rad qs a ha he]
    exact (((((h.trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).mono le_rfl

/- Embedding the complete call preserves the whole caller layout. -/
theorem run_embedded {J A : Type} [DecidableEq J]
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → A}
    {M : A → TM2.Stmt (fun _ : J => Bool) A Bool} {b : Bool} (hm : Embeds E φ (prog b) M)
    {n k : ℕ} (xs : List (Fin k)) (hl : xs.length = k) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad)
    (v : Bool) (S : J → List Bool)
    (hS : Agree E (boundary k (context n k rad qs) (bitEncode (xs.map Fin.val))) S) :
    RunLe M (time b k rad qs (bitEncode (xs.map Fin.val))) ⟨some (φ (.parse .copy)), v, S⟩
      ⟨some (φ (.done (verdict xs b rad qs))), false, S⟩ :=
  ClosestValidityTools.embed_to hm (run xs hl b rad qs hk hqs v) hS hS (fun _ _ => rfl)

end Cslib.Complexity.CompletePatternCall
