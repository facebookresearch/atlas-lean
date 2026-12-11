/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBudgetClock
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestCountUnaryNat
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestUnaryMin
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestFrameSeries
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationRelativeFamily
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationTwoRadiusFilter

@[expose] public section

/-! # Canonical setup for the relative-permutation search -/

namespace Cslib.Complexity.ClosestRelativePrep

open Equiv Equiv.Perm Function _root_.Turing Computability
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding

inductive K | family (j : PermutationRelativeFamily.K) | clock (j : ClosestBudgetClock.K)
  | filter (j : PermutationTwoRadiusFilter.K) | numeral (j : CountUnaryNat.K)
  | cap (j : UnaryMin.K) | temp | reversed | context
  deriving DecidableEq, Fintype

inductive Lab | family (l : PermutationRelativeFamily.Lab) | clock (l : ClosestBudgetClock.Lab)
  | copyRad | restoreRad | moveRad | filter (l : PermutationTwoRadiusFilter.Lab)
  | numeral (l : CountUnaryNat.Lab) | copyDegree | restoreDegree | seedCap | cap (l : UnaryMin.Lab)
  | frameTargets | frameMarker | frameDegree | frameRadius | flushContext | ready | reject
  deriving DecidableEq, Fintype

abbrev targets : K := .filter PermutationTwoRadiusFilter.familyStack
abbrev degree : K := .filter PermutationTwoRadiusFilter.degreeStack
abbrev radius : K := .filter .radius
abbrev doubled : K := .filter PermutationTwoRadiusFilter.doubledRadius
abbrev unaryD : K := .clock .out
abbrev marker : K := .numeral .value
abbrev trialCount : K := .cap .output
abbrev threshold : K := .clock ClosestBudgetClock.keyStack

def familyKey (j : PermutationRelativeFamily.K) : K :=
  if j = .output then targets else if j = PermutationRelativeFamily.degreeStack then degree else
    .family j

def familyEmb : SEmb (fun _ : PermutationRelativeFamily.K => Bool) (fun _ : K => Bool) where
  e := familyKey
  inj a j h := by
    by_cases ha : a = .output <;> by_cases hj : j = .output <;>
      by_cases hd : a = PermutationRelativeFamily.degreeStack <;>
      by_cases hk : j = PermutationRelativeFamily.degreeStack <;> simp_all [familyKey]
  ι _ := Equiv.refl Bool

def clockEmb : SEmb (fun _ : ClosestBudgetClock.K => Bool) (fun _ : K => Bool) :=
  ⟨.clock,fun _ _ h => K.clock.inj h,fun _ => Equiv.refl Bool⟩

def filterEmb : SEmb (fun _ : PermutationTwoRadiusFilter.K => Bool) (fun _ : K => Bool) :=
  ⟨.filter,fun _ _ h => K.filter.inj h,fun _ => Equiv.refl Bool⟩

def numeralKey : CountUnaryNat.K → K
  | .input => degree
  | j => .numeral j

def numeralEmb : SEmb (fun _ : CountUnaryNat.K => Bool) (fun _ : K => Bool) :=
  ⟨numeralKey,by decide,fun _ => Equiv.refl Bool⟩

def capKey : UnaryMin.K → K
  | .right => doubled
  | j => .cap j

def capEmb : SEmb (fun _ : UnaryMin.K => Bool) (fun _ : K => Bool) :=
  ⟨capKey,by decide,fun _ => Equiv.refl Bool⟩

def familyLab : PermutationRelativeFamily.Lab → Lab
  | .done => .clock ClosestBudgetClock.start
  | l => .family l

def radiusStart (block : Bool) : Lab := if block then .copyRad else .moveRad

def clockLab (block : Bool) : ClosestBudgetClock.Lab → Lab
  | .done => radiusStart block
  | l => .clock l

def filterLab : PermutationTwoRadiusFilter.Lab → Lab
  | .done true => .numeral .copy
  | .done false => .reject
  | l => .filter l

def numeralLab : CountUnaryNat.Lab → Lab
  | .done => .copyDegree
  | l => .numeral l

def capLab : UnaryMin.Lab → Lab
  | .done => .frameTargets
  | l => .cap l

def prog (block : Bool) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .family l => mapS familyEmb familyLab (PermutationRelativeFamily.prog block l)
  | .clock l => mapS clockEmb (clockLab block) (ClosestBudgetClock.prog l)
  | .copyRad => moveB unaryD .temp some id .copyRad .restoreRad
  | .restoreRad => splitB .temp unaryD radius some id id .restoreRad .moveRad
  | .moveRad => moveB unaryD radius some id .moveRad (.filter (.identity .init))
  | .filter l => mapS filterEmb filterLab (PermutationTwoRadiusFilter.prog true l)
  | .numeral l => mapS numeralEmb numeralLab (CountUnaryNat.prog l)
  | .copyDegree => moveB degree .temp some id .copyDegree .restoreDegree
  | .restoreDegree => splitB .temp degree (.cap .left) some id id .restoreDegree .seedCap
  | .seedCap => .push trialCount (fun _ => true) (.goto fun _ => .cap .loop)
  | .cap l => mapS capEmb capLab (UnaryMin.prog l)
  | .frameTargets => emitFrame targets .reversed some id .frameTargets .frameMarker
  | .frameMarker => emitFrame marker .reversed some id .frameMarker .frameDegree
  | .frameDegree => emitFrame degree .reversed some id .frameDegree .frameRadius
  | .frameRadius => emitFrame radius .reversed some id .frameRadius .flushContext
  | .flushContext => moveB .reversed .context some id .flushContext .ready
  | .ready | .reject => .halt

private lemma family_embeds (block : Bool) :
    Embeds familyEmb familyLab (PermutationRelativeFamily.prog block) (prog block) := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma clock_embeds (block : Bool) :
    Embeds clockEmb (clockLab block) ClosestBudgetClock.prog (prog block) := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma filter_embeds (block : Bool) :
    Embeds filterEmb filterLab (PermutationTwoRadiusFilter.prog true) (prog block) := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma numeral_embeds (block : Bool) :
    Embeds numeralEmb numeralLab CountUnaryNat.prog (prog block) := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma cap_embeds (block : Bool) : Embeds capEmb capLab UnaryMin.prog (prog block) := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

def initial (rows : List Bool) (d : ℕ) : K → List Bool
  | .family j => PermutationRelativeFamily.boundary rows [] [] j
  | .clock j => ClosestBudgetClock.initial d [] j
  | _ => []

abbrev rad (block : Bool) (d : ℕ) : ℕ := if block then 2*d else d

/- The context used by every size trial; the lazy enum adds its own k-specific header. -/
def sharedCtx (rowBits : List Bool) (n r : ℕ) : List Bool :=
  delimit rowBits ++ delimit (encodeNat n) ++ delimit (List.replicate n true) ++
    delimit (List.replicate r true)

private lemma frameSpec (block : Bool) :
    FrameSeries (prog block) K.reversed .frameTargets .flushContext [targets,marker,degree,
      radius] := by
  refine .cons rfl (by decide) (by decide) (.cons rfl (by decide) (by decide) ?_)
  refine .cons rfl (by decide) (by decide) (.cons rfl (by decide) (by decide) (.nil _))

private lemma scale_run (block : Bool) (d : ℕ) (S : K → List Bool) (v : Bool)
    (hd : S unaryD = List.replicate d true) (hr : S radius = []) (ht : S .temp = []) :
    ∃ w, RunLe (prog block) (3*d+3) ⟨some (radiusStart block),v,S⟩
      ⟨some (.filter (.identity .init)),w,
        update (update S unaryD []) radius (List.replicate (rad block d) true)⟩ := by
  cases block with
  | false =>
    obtain ⟨w,h⟩ := ClosestValidityTools.move_run (M := prog false) (a := unaryD) (b := radius)
      (self := .moveRad) (next := .filter (.identity .init)) rfl (by decide) S v
    rw [hd,hr,List.reverse_replicate,List.append_nil,List.length_replicate] at h
    exact ⟨w,h.mono (by omega)⟩
  | true =>
    let T := update S radius (List.replicate d true)
    have hc := ClosestValidityTools.copy_run (M := prog true) (a := unaryD) (b := radius) (t :=
      K.temp)
      (first := .copyRad) (second := .restoreRad) (next := .moveRad)
      rfl rfl (by decide) (by decide) (by decide) S v ht
    rw [hd,hr,List.append_nil,List.length_replicate] at hc
    obtain ⟨w,h⟩ := ClosestValidityTools.move_run (M := prog true) (a := unaryD) (b := radius)
      (self := .moveRad) (next := .filter (.identity .init)) rfl (by decide) T false
    have hD : T unaryD = List.replicate d true := by simp [T,hd]
    have hR : T radius = List.replicate d true := by simp [T]
    rw [hD,hR,List.reverse_replicate,← List.replicate_add,List.length_replicate] at h
    have he : update (update T unaryD []) radius (List.replicate (d+d) true) =
        update (update S unaryD []) radius (List.replicate (rad true d) true) := by
      funext j
      by_cases h₁ : j=radius <;> by_cases h₂ : j=unaryD <;>
        simp [T,h₁,h₂,show d+d=2*d by omega]
    rw [he] at h
    exact ⟨w,(hc.trans h).mono (by omega)⟩

/- Compile the canonical family, produce the unary radius, and perform the two-radius test. -/
def beforeFilterTime (b : Bool) (n R N d : ℕ) : ℕ :=
  PermutationRelativeFamily.time b n R N + ClosestBudgetClock.time d + 3*d+3

def filterFamily {n : ℕ} (b : Bool) (p : Perm (Fin n)) (qs : List (Perm (Fin n))) : List (Perm
  (Fin (n+1))) :=
  qs.map (PermutationRelativeFamily.relative b p)

lemma targetBits_eq {n : ℕ} (b : Bool) (p : Perm (Fin n)) (qs : List (Perm (Fin n))) :
    PermutationRelativeFamily.resultBits b p qs = PermutationTwoRadiusFilter.family (filterFamily
      b p qs) := by
  rw [PermutationRelativeFamily.resultBits_eq_encode]
  unfold PermutationTwoRadiusFilter.family filterFamily
  rw [List.map_map]
  rfl

private lemma familyBoundary_other (w u r : List Bool) (j : PermutationRelativeFamily.K)
    (ho : j ≠ .output) (hd : j ≠ PermutationRelativeFamily.degreeStack) :
    PermutationRelativeFamily.boundary w u r j = PermutationRelativeFamily.boundary w [] [] j := by
  cases j with
  | output => contradiction
  | count c => cases c <;> first | rfl | exact (hd rfl).elim
  | _ => rfl

private lemma family_clock_filter {n : ℕ} (b : Bool) (p : Perm (Fin n)) (qs : List (Perm (Fin n)))
    (d : ℕ) (v : Bool) :
    let input := PermutationRelativeFamily.familyBits (p::qs)
    let fs := filterFamily b p qs
    let rowBits := PermutationTwoRadiusFilter.family fs
    let r := rad b d
    ∃ T, RunLe (prog b)
      (beforeFilterTime b (n+1) input.length qs.length d + PermutationTwoRadiusFilter.time (n+1)
        rowBits.length r)
      ⟨some (.family .copy),v,initial input d⟩
      ⟨some (filterLab (.done (PermutationTwoRadiusFilter.passes fs r))),false,T⟩ ∧
      Agree filterEmb (PermutationTwoRadiusFilter.result true rowBits (n+1) r) T ∧
      T marker = [] ∧ T (.numeral .fuel) = [] ∧ T (.numeral .temp) = [] ∧ T (.cap .left) = [] ∧
      T trialCount = [] ∧ T .temp = [] ∧ T .reversed = [] ∧ T .context = [] := by
  let input := PermutationRelativeFamily.familyBits (p::qs)
  let fs := filterFamily b p qs
  let rowBits := PermutationTwoRadiusFilter.family fs
  let r := rad b d
  let S0 := initial input d
  let S1 := update (update S0 targets rowBits) degree (List.replicate (n+1) true)
  let S2 := update S1 unaryD (List.replicate d true)
  let S3 := update (update S2 unaryD []) radius (List.replicate r true)
  obtain ⟨w1,h1⟩ := PermutationRelativeFamily.run p qs b v
  have hF : Agree familyEmb (PermutationRelativeFamily.boundary input [] []) S0 := by
    intro j
    change S0 (familyKey j) = (PermutationRelativeFamily.boundary input [] [] j).map id
    rw [List.map_id]
    by_cases ho : j = .output
    · subst j; rfl
    · by_cases hd : j = PermutationRelativeFamily.degreeStack
      · subst j; rfl
      · simp [familyKey,ho,hd,S0,initial]
  have hF' : Agree familyEmb (PermutationRelativeFamily.boundary input
      (List.replicate (n+1) true) (PermutationRelativeFamily.resultBits b p qs)) S1 := by
    intro j
    change S1 (familyKey j) = (PermutationRelativeFamily.boundary input _ _ j).map id
    rw [List.map_id, targetBits_eq]
    by_cases ho : j = .output
    · subst j; rfl
    · by_cases hd : j = PermutationRelativeFamily.degreeStack
      · subst j; rfl
      · rw [familyBoundary_other _ _ _ _ ho hd]
        simp [familyKey,ho,hd,S1,S0,initial]
  have S1frame : Frame familyEmb S0 S1 := by
    intro j hj
    have hD : j ≠ degree := fun h => hj PermutationRelativeFamily.degreeStack (by rw [h]; rfl)
    have hT : j ≠ targets := fun h => hj .output (by rw [h]; rfl)
    simp [S1,hD,hT]
  have R1 := ClosestValidityTools.embed_to (family_embeds b) h1 hF hF' S1frame
  have hC : Agree clockEmb (ClosestBudgetClock.initial d []) S1 := by
    intro j
    change S1 (.clock j) = (ClosestBudgetClock.initial d [] j).map id
    rw [List.map_id]
    rfl
  have hC' : Agree clockEmb (ClosestBudgetClock.output d []) S2 := by
    intro j
    change S2 (.clock j) = (ClosestBudgetClock.output d [] j).map id
    rw [List.map_id]
    cases j with
    | out => simp [S2,ClosestBudgetClock.output,ClosestBudgetClock.layout]
    | order => rfl
  have R2 := ClosestValidityTools.embed_to (clock_embeds b) (ClosestBudgetClock.run d [] w1)
    hC hC' (by intro j hj; have he : j≠unaryD := fun h => hj .out (by rw [h]; rfl); simp [S2,he])
  obtain ⟨w3,R3⟩ := scale_run b d S2 false rfl rfl rfl
  have hFilter : Agree filterEmb (PermutationTwoRadiusFilter.boundary rowBits (n+1) r) S3 := by
    intro j
    change S3 (.filter j) = (PermutationTwoRadiusFilter.boundary rowBits (n+1) r j).map id
    rw [List.map_id]
    cases j with
    | scan s =>
      cases s with
      | inner q =>
        cases q with
        | wire s => cases s <;> rfl
        | _ => rfl
      | _ => rfl
    | identity s => cases s <;> rfl
    | _ => rfl
  obtain ⟨T,hr,ha,hf⟩ := PermutationTwoRadiusFilter.run_embedded filterEmb filterLab
    (filter_embeds b)
    fs r w3 S3 hFilter
  refine ⟨T,((R1.trans R2).trans R3).trans hr,ha,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    first | rw [hf _ (by intro _ h; cases h)]; rfl

private lemma package_run (b : Bool) (R : List Bool) (m r : ℕ) (S : K → List Bool) (v : Bool)
    (hT : S targets = R) (hD : S degree = List.replicate m true)
    (hR : S radius = List.replicate r true) (h2R : S doubled = List.replicate (2 * r) true)
    (hb : S marker = []) (hf : S (.numeral .fuel) = []) (hq : S (.numeral .temp) = [])
    (hl : S (.cap .left) = []) (ho : S trialCount = []) (ht : S .temp = [])
    (hv : S .reversed = []) (hc : S .context = []) :
    ∃ w T, RunLe (prog b) (CountUnaryNat.time m + 100*(R.length+m+r+1))
      ⟨some (.numeral .copy),v,S⟩ ⟨some .ready,w,T⟩ ∧
      T .context = sharedCtx R m r ∧ T trialCount = List.replicate (min m (2*r)+1) true := by
  let U := update S marker (encodeNat m)
  have hU1 : Agree numeralEmb (CountUnaryNat.st m 0 0) S := by
    intro j
    cases j <;> simp [numeralEmb,numeralKey,CountUnaryNat.st,hD,hb,hf,hq,show encodeNat 0=[] from
      rfl]
  have hU2 : Agree numeralEmb (CountUnaryNat.st m 0 m) U := by
    intro j
    cases j <;> simp [U,numeralEmb,numeralKey,CountUnaryNat.st,hD,hf,hq]
  have hUf : Frame numeralEmb S U := by
    intro j hj
    have he : j≠marker := fun hh => hj .value (by rw [hh]; rfl)
    simp [U,he]
  have R1 := ClosestValidityTools.embed_to (numeral_embeds b) (CountUnaryNat.run m v) hU1 hU2 hUf
  let V := update U (.cap .left) (List.replicate m true)
  have R2 := ClosestValidityTools.copy_run (M := prog b) (a := degree) (b := K.cap .left) (t :=
    K.temp)
    (first := .copyDegree) (second := .restoreDegree) (next := .seedCap)
    rfl rfl (by decide) (by decide) (by decide) U false (by simp [U,ht])
  rw [show U degree = List.replicate m true by simp [U,hD],
    show U (.cap .left) = [] by simp [U,hl],List.append_nil,List.length_replicate] at R2
  let W := update V trialCount [true]
  have R3 : Run (prog b) 1 ⟨some .seedCap,false,V⟩ ⟨some (.cap .loop),false,W⟩ := by
    apply Run.single
    have he : V trialCount = [] := by simp [V,U,ho]
    simp [prog,TM2.stepAux,W,he]
  let cap := min m (2*r)+1
  let X := update (update (update W (.cap .left) []) doubled []) trialCount (List.replicate cap
    true)
  have hcap₁ : Agree capEmb (UnaryMin.st m (2*r) [true]) W := by
    intro j
    cases j <;> simp [capEmb,capKey,UnaryMin.st,W,V,U,h2R]
  have hRep : List.replicate (min m (2*r)) true ++ [true] = List.replicate cap true := by
    simp only [cap,List.replicate_add,List.replicate_one]
  have hcap₂ : Agree capEmb (UnaryMin.st 0 0 (List.replicate (min m (2*r)) true ++ [true])) X := by
    intro j
    cases j <;> simp [capEmb,capKey,UnaryMin.st,X,hRep]
  have hcapf : Frame capEmb W X := by
    intro j hj
    have hL : j≠.cap .left := fun hh => hj .left (by rw [hh]; rfl)
    have hR' : j≠doubled := fun hh => hj .right (by rw [hh]; rfl)
    have hO : j≠trialCount := fun hh => hj .output (by rw [hh]; rfl)
    simp [X,hL,hR',hO]
  have R4 := ClosestValidityTools.embed_to (cap_embeds b) (UnaryMin.run m (2*r) [true] false)
    hcap₁ hcap₂ hcapf
  obtain ⟨w5,Y,R5,hY,_,hFr⟩ := (frameSpec b).run X false
  have hXT : X targets = R := by simp [X,W,V,U,hT]
  have hXB : X marker = encodeNat m := by simp [X,W,V,U]
  have hXD : X degree = List.replicate m true := by simp [X,W,V,U,hD]
  have hXR : X radius = List.replicate r true := by simp [X,W,V,U,hR]
  have hXV : X .reversed = [] := by simp [X,W,V,U,hv]
  have hXC : X .context = [] := by simp [X,W,V,U,hc]
  have hYP : Y .reversed = (sharedCtx R m r).reverse := by
    simpa only [seriesBits,List.flatMap_cons,List.flatMap_nil,hXT,hXB,hXD,hXR,hXV,
      List.append_nil,List.append_assoc,sharedCtx] using hY
  have hYC : Y .context = [] := (hFr .context (by decide) (by decide)).trans hXC
  have hYcount : Y trialCount = List.replicate cap true := by
    rw [hFr trialCount (by decide) (by decide)]
    simp [X]
  obtain ⟨w,R6⟩ := ClosestValidityTools.move_run (M := prog b) (a := K.reversed) (b := K.context)
    (self := .flushContext) (next := .ready) rfl (by decide) Y w5
  rw [hYP,hYC,List.reverse_reverse,List.append_nil,List.length_reverse] at R6
  let T := update (update Y .reversed []) .context (sharedCtx R m r)
  have hTs : seriesTime X [targets,marker,degree,radius] = R.length+m.size+m+r+4 := by
    simp only [seriesTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hXT,hXB,hXD,hXR,
      List.length_replicate,length_encodeNat]
    omega
  have hSz : (sharedCtx R m r).length = 2*(R.length+m.size+m+r)+4 := by
    simp only [sharedCtx,List.length_append,length_delimit,List.length_replicate,length_encodeNat]
    omega
  rw [hTs] at R5
  refine ⟨w,T,(((((R1.trans R2).trans (R3.le le_rfl)).trans R4).trans R5).trans R6).mono ?_,?_,?_⟩
  · have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  · simp [T]
  · simpa [T,cap] using hYcount

/- Total canonical setup time, including a conservative linear bound after the prefilter. -/
def time (b : Bool) (n L N R d : ℕ) : ℕ := beforeFilterTime b n L N d +
  PermutationTwoRadiusFilter.time n R (rad b d) + CountUnaryNat.time n + 100*(R+n+rad b d+1)

/- The preprocessing either rejects on an exact failed reference bound or produces the literal
shared context and the unary clock for all permitted size trials. -/
theorem run {n : ℕ} (b : Bool) (p : Perm (Fin n)) (qs : List (Perm (Fin n))) (d : ℕ) (v : Bool) :
    let ws := PermutationRelativeFamily.familyBits (p::qs)
    let fs := filterFamily b p qs
    let R := PermutationTwoRadiusFilter.family fs
    let r := rad b d
    let pass := PermutationTwoRadiusFilter.passes fs r
    ∃ w T, RunLe (prog b) (time b (n+1) ws.length qs.length R.length d)
      ⟨some (.family .copy),v,initial ws d⟩ ⟨some (if pass then .ready else .reject),w,T⟩ ∧
      (pass = true → T .context = sharedCtx R (n+1) r ∧
        T trialCount = List.replicate (min (n+1) (2*r)+1) true) := by
  intro ws fs R r pass
  obtain ⟨S,hs,hsAgree,hb,hf,hq,hl,ho,ht,hv,hc⟩ := family_clock_filter b p qs d v
  change RunLe (prog b) _ _ ⟨some (filterLab (.done pass)),false,S⟩ at hs
  cases hP : pass with
  | false =>
    rw [hP] at hs
    refine ⟨false,S,hs.mono ?_,by intro hh; cases hh⟩
    unfold time
    dsimp only [ws,fs,R,r]
    omega
  | true =>
    rw [hP] at hs
    have hh (j : PermutationTwoRadiusFilter.K) : S (.filter j) =
        PermutationTwoRadiusFilter.result true R (n+1) r j := by
      have h := hsAgree j
      change S (.filter j) = (PermutationTwoRadiusFilter.result true R (n+1) r j).map id at h
      simpa only [List.map_id] using h
    have ha : S targets = R := hh _
    have hd : S degree = List.replicate (n+1) true := hh _
    have hr : S radius = List.replicate r true := hh _
    have h2 : S doubled = List.replicate (2*r) true := hh _
    obtain ⟨w,T,hp,hc',hk'⟩ := package_run b R (n+1) r S false ha hd hr h2 hb hf hq hl ho ht hv hc
    refine ⟨w,T,(hs.trans hp).mono ?_,fun _ => ⟨hc',hk'⟩⟩
    unfold time
    dsimp only [ws,fs,R,r]
    omega

end Cslib.Complexity.ClosestRelativePrep
