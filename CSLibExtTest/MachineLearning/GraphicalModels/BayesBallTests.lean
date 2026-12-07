/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.BayesBall

/-!
# Tests for Bayes-ball

The six-node network of Shachter (1998), Fig. 4a, relabeled in topological order (source nodes
1, 3, 2, 6, 5, 4 become `0, …, 5`), checked three ways:

* agreement of Bayes-ball with d-separation (`BayesNet.DSeparated`) on all 672 triples
  `(x, y, Z)` with `x ∉ Z` and `y ∉ Z`, through an independent oracle that enumerates the simple
  paths of the skeleton and tests blocking node by node; the oracle's correctness lemmas do not
  use Bayes-ball;
* the source's worked example, Fig. 4b (`J = {6}`, `K = {1, 3}` in source labels), and the set
  form of the equivalence on it;
* the boundary of the domain: an observed start node sends the ball nowhere, while d-separation
  ignores the end nodes of a path.
-/

@[expose] public section

namespace CSLibExtTest.MachineLearning.GraphicalModels.BayesBall

open Cslib.MachineLearning.GraphicalModels Finset Convexity

/-! ### An independent d-separation oracle -/

namespace Oracle

variable {α : Type*} {n : ℕ} (b : BayesNet α n)

/-- `descB b f m d`: whether `d` is reached from `m` along at most `f` edges. -/
def descB : ℕ → Fin n → Fin n → Bool
  | 0, m, d => m == d
  | f + 1, m, d => m == d || (List.finRange n).any fun c => decide (b.Edge m c) && descB f c d

/-- Blocking of the consecutive nodes `u, m, w` by `Z` as a Boolean, clause by clause as in
`BayesNet.BlockedAt`. -/
def blockedB (Z : Finset (Fin n)) (u m w : Fin n) : Bool :=
  if decide (b.Edge u m) && decide (b.Edge w m) then
    !((List.finRange n).any fun d => descB b n m d && decide (d ∈ Z))
  else decide (m ∈ Z)

/-- The simple skeleton paths ending at `y` that extend the reversed prefix `u :: rest`, with
`f` steps of fuel. -/
def extend (y : Fin n) : ℕ → List (Fin n) → List (List (Fin n))
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, u :: rest =>
    if u == y then [(u :: rest).reverse] else
      (List.finRange n).flatMap fun w =>
        if (decide (b.Edge u w) || decide (b.Edge w u)) && !(u :: rest).contains w then
          extend y f (w :: u :: rest)
        else []

/-- Whether some three consecutive nodes of a list are blocked by `Z`. -/
def pathBlockedB (Z : Finset (Fin n)) : List (Fin n) → Bool
  | u :: m :: w :: rest => blockedB b Z u m w || pathBlockedB Z (m :: w :: rest)
  | _ => false

/-- The oracle: every simple skeleton path from `x` to `y` is blocked by `Z`. -/
def dsepB (x y : Fin n) (Z : Finset (Fin n)) : Bool :=
  (extend b y (n + 1) [x]).all fun p => pathBlockedB b Z p

private theorem bb_o_descB_sound {α : Type*} {n : ℕ}
    (b : BayesNet α n) (f : ℕ) (m d : Fin n)
    (h : descB b f m d = true) : b.IsDescendant m d := by
  induction f generalizing m with
  | zero =>
    simp only [descB] at h
    have heq : m = d := beq_iff_eq.mp h
    subst heq
    exact Relation.ReflTransGen.refl
  | succ f ih =>
    simp only [descB] at h
    simp only [Bool.or_eq_true_iff] at h
    cases h with
    | inl heq =>
      have hmd : m = d := beq_iff_eq.mp heq
      subst hmd
      exact Relation.ReflTransGen.refl
    | inr hany =>
      simp only [List.any_eq_true] at hany
      obtain ⟨c, _, hc⟩ := hany
      simp only [Bool.and_eq_true_iff] at hc
      obtain ⟨hedge, hrec⟩ := hc
      have hEdge : b.Edge m c := of_decide_eq_true hedge
      have hRest : b.IsDescendant c d := ih c hrec
      exact (Relation.ReflTransGen.single hEdge).trans hRest

private theorem bb_o_descB_complete_aux {α : Type*} {n : ℕ}
    (b : BayesNet α n) (f : ℕ) (m d : Fin n)
    (h : b.IsDescendant m d) (hle : d.val ≤ m.val + f) :
    descB b f m d = true := by
  induction f generalizing m with
  | zero =>
    have hle0 : d.val ≤ m.val := by omega
    have hle1 : m ≤ d := BayesNet.IsDescendant.le b h
    have hval : m.val ≤ d.val := Fin.le_def.mp hle1
    have heq : m.val = d.val := le_antisymm hval hle0
    have hmeq : m = d := Fin.eq_of_val_eq heq
    subst hmeq
    simp [descB]
  | succ f ih =>
    by_cases heq : m = d
    · subst heq
      simp [descB]
    · have hcases := Relation.ReflTransGen.cases_head h
      cases hcases with
      | inl hmd =>
        exact absurd hmd heq
      | inr hex =>
        obtain ⟨c, hEdge, hRest⟩ := hex
        have hlt : m < c := BayesNet.Edge.lt b hEdge
        have hval : m.val < c.val := Fin.lt_def.mp hlt
        have hle2 : d.val ≤ c.val + f := by omega
        have hrec : descB b f c d = true := ih c hRest hle2
        have hdec : decide (b.Edge m c) = true :=
          decide_eq_true hEdge
        have hany : ((List.finRange n).any fun c =>
            decide (b.Edge m c) && descB b f c d) = true := by
          simp only [List.any_eq_true]
          exact ⟨c, List.mem_finRange c,
            Bool.and_eq_true_iff.mpr ⟨hdec, hrec⟩⟩
        simp [descB, hany]

/-- **O1.** With fuel $n$, `descB` decides the descendant relation: $d$ is reached from $m$ along
at most $n$ edges iff $d$ is a descendant of $m$. -/
theorem descB_iff (m d : Fin n) : descB b n m d = true ↔ b.IsDescendant m d := by
  constructor
  · intro h
    exact bb_o_descB_sound b n m d h
  · intro h
    have hle : d.val ≤ m.val + n := by
      have hd : d.val < n := d.isLt
      omega
    exact bb_o_descB_complete_aux b n m d h hle

private theorem bb_o_blockedB_any {α : Type*} {n : ℕ}
    (b : BayesNet α n) (Z : Finset (Fin n)) (m : Fin n) :
    ((List.finRange n).any fun d =>
      descB b n m d && decide (d ∈ Z)) = true ↔
      ∃ d, b.IsDescendant m d ∧ d ∈ (↑Z : Set (Fin n)) := by
  constructor
  · intro h
    simp only [List.any_eq_true] at h
    obtain ⟨d, _, hAnd⟩ := h
    simp only [Bool.and_eq_true_iff] at hAnd
    obtain ⟨hDesc, hMem⟩ := hAnd
    have hD : b.IsDescendant m d := (descB_iff b m d).mp hDesc
    have hMFin : d ∈ Z := of_decide_eq_true hMem
    have hM : d ∈ (↑Z : Set (Fin n)) := Finset.mem_coe.mpr hMFin
    exact ⟨d, hD, hM⟩
  · intro h
    obtain ⟨d, hD, hM⟩ := h
    have hDesc : descB b n m d = true := (descB_iff b m d).mpr hD
    have hMFin : d ∈ Z := Finset.mem_coe.mp hM
    have hDec : decide (d ∈ Z) = true := decide_eq_true hMFin
    simp only [List.any_eq_true]
    exact ⟨d, List.mem_finRange d,
      Bool.and_eq_true_iff.mpr ⟨hDesc, hDec⟩⟩

/-- **O2.** `blockedB` decides `BayesNet.BlockedAt`. -/
theorem blockedB_iff (Z : Finset (Fin n)) (u m w : Fin n) :
    blockedB b Z u m w = true ↔ b.BlockedAt (Z : Set (Fin n)) u m w := by
  by_cases hcol : b.Edge u m ∧ b.Edge w m
  · obtain ⟨heu, hew⟩ := hcol
    have hdu : decide (b.Edge u m) = true := decide_eq_true heu
    have hdw : decide (b.Edge w m) = true := decide_eq_true hew
    have hLHS : blockedB b Z u m w =
        !((List.finRange n).any fun d =>
          descB b n m d && decide (d ∈ Z)) := by
      simp [blockedB, hdu, hdw]
    have hRHS : b.BlockedAt (Z : Set (Fin n)) u m w ↔
        ∀ d, b.IsDescendant m d → d ∉ (↑Z : Set (Fin n)) := by
      simp [BayesNet.BlockedAt, heu, hew]
    rw [hLHS, hRHS]
    constructor
    · intro hNot d hDesc hMem
      have hAny : ((List.finRange n).any fun d =>
          descB b n m d && decide (d ∈ Z)) = true :=
        (bb_o_blockedB_any b Z m).mpr ⟨d, hDesc, hMem⟩
      simp [hAny] at hNot
    · intro hall
      by_cases hAny : ((List.finRange n).any fun d =>
          descB b n m d && decide (d ∈ Z)) = true
      · have hex := (bb_o_blockedB_any b Z m).mp hAny
        obtain ⟨d, hDesc, hMem⟩ := hex
        exact False.elim (hall d hDesc hMem)
      · have hFalse : ((List.finRange n).any fun d =>
            descB b n m d && decide (d ∈ Z)) = false :=
          Bool.eq_false_iff.mpr hAny
        simp [hFalse]
  · have hMemIff : decide (m ∈ Z) = true ↔
        m ∈ (↑Z : Set (Fin n)) := by
      constructor
      · intro h
        have hFin : m ∈ Z := of_decide_eq_true h
        exact Finset.mem_coe.mpr hFin
      · intro h
        have hFin : m ∈ Z := Finset.mem_coe.mp h
        exact decide_eq_true hFin
    by_cases ha : b.Edge u m
    · by_cases hb : b.Edge w m
      · exact absurd ⟨ha, hb⟩ hcol
      · have hdb : decide (b.Edge w m) = false :=
          decide_eq_false hb
        have hLHS : blockedB b Z u m w = decide (m ∈ Z) := by
          simp [blockedB, hdb]
        have hRHS : b.BlockedAt (Z : Set (Fin n)) u m w ↔
            m ∈ (↑Z : Set (Fin n)) := by
          simp [BayesNet.BlockedAt, hb]
        rw [hLHS, hRHS]
        exact hMemIff
    · have hda : decide (b.Edge u m) = false :=
        decide_eq_false ha
      have hLHS : blockedB b Z u m w = decide (m ∈ Z) := by
        simp [blockedB, hda]
      have hRHS : b.BlockedAt (Z : Set (Fin n)) u m w ↔
          m ∈ (↑Z : Set (Fin n)) := by
        simp [BayesNet.BlockedAt, ha]
      rw [hLHS, hRHS]
      exact hMemIff

private theorem bb_o_extend_sound {α : Type*} {n : ℕ}
    (b : BayesNet α n) (y x : Fin n) (f : ℕ)
    (stack : List (Fin n)) (hNodup : stack.Nodup)
    (hChain : stack.reverse.IsChain b.Adj)
    (hHead : stack.reverse.head? = some x)
    (p : List (Fin n)) (hMem : p ∈ extend b y f stack) :
    b.IsPath x y p := by
  induction f generalizing stack with
  | zero =>
    simp [extend] at hMem
  | succ f ih =>
    cases stack with
    | nil =>
      simp [extend] at hMem
    | cons u rest =>
      simp only [extend] at hMem
      by_cases heqB : (u == y) = true
      · have heq : u = y := beq_iff_eq.mp heqB
        simp [heqB] at hMem
        have hEq : p = (u :: rest).reverse := by
          simpa using hMem
        subst hEq
        simp only [BayesNet.IsPath]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact List.nodup_reverse.mpr hNodup
        · exact hChain
        · exact hHead
        · have hLastU : ((u :: rest).reverse).getLast? = some u := by
            simp
          simp [heq]
      · have hFalse : (u == y) = false :=
          Bool.eq_false_iff.mpr heqB
        simp [hFalse] at hMem
        obtain ⟨w, hCond, hIf⟩ := hMem
        have hAdj : b.Adj u w := hCond.1
        have hNotMem : w ∉ (u :: rest) := by
          simpa [List.mem_cons] using hCond.2
        have hNodup' : (w :: u :: rest).Nodup :=
          List.nodup_cons.mpr ⟨hNotMem, hNodup⟩
        have hRevEq : (w :: u :: rest).reverse =
            (u :: rest).reverse ++ [w] :=
          List.reverse_cons
        have hChain' : (w :: u :: rest).reverse.IsChain b.Adj := by
          rw [hRevEq]
          apply List.IsChain.append hChain
            (List.IsChain.singleton w)
          intro a ha c hc2
          simp at ha
          simp at hc2
          subst ha
          subst hc2
          exact hAdj
        have hHead' : (w :: u :: rest).reverse.head? = some x := by
          rw [hRevEq, List.head?_append, hHead]
          simp
        exact ih (w :: u :: rest) hNodup' hChain' hHead' hIf

private theorem bb_o_extend_complete {α : Type*} {n : ℕ}
    (b : BayesNet α n) (y x : Fin n) (f : ℕ)
    (stack : List (Fin n)) (p : List (Fin n))
    (hPath : b.IsPath x y p)
    (hPrefix : stack.reverse <+: p)
    (hLen : p.length + 1 ≤ stack.length + f)
    (hHead : stack.reverse.head? = some x) :
    p ∈ extend b y f stack := by
  induction f generalizing stack with
  | zero =>
    simp [extend]
    have hLe : (stack.reverse).length ≤ p.length :=
      List.IsPrefix.length_le hPrefix
    have hRevLen : (stack.reverse).length = stack.length :=
      List.length_reverse
    omega
  | succ f ih =>
    cases stack with
    | nil =>
      simp at hHead
    | cons u rest =>
      simp only [BayesNet.IsPath] at hPath
      obtain ⟨hNodupP, hChainP, hHeadP, hLastP⟩ := hPath
      by_cases heqB : (u == y) = true
      · have heq : u = y := beq_iff_eq.mp heqB
        have hNe : p ≠ [] := by
          intro hNil
          subst hNil
          simp at hHeadP
        have hyPrefix : y ∈ (u :: rest).reverse := by
          simp [heq]
        have hGetLastEq : p.getLast hNe = y :=
          List.getLast_of_getLast?_eq_some hLastP
        have hMem : p.getLast hNe ∈ (u :: rest).reverse := by
          rw [hGetLastEq]
          exact hyPrefix
        have hEqPrefix : (u :: rest).reverse = p :=
          List.Nodup.eq_of_getLast_mem_of_prefix hPrefix hMem hNodupP
        have hEqP : p = (u :: rest).reverse := hEqPrefix.symm
        simp [extend, heqB, hEqP]
      · have hFalse : (u == y) = false :=
          Bool.eq_false_iff.mpr heqB
        have hNe : u ≠ y := fun heq => heqB (beq_iff_eq.mpr heq)
        obtain ⟨suffix, hEq⟩ := hPrefix
        cases suffix with
        | nil =>
          have hPEq : p = (u :: rest).reverse := by
            simpa using hEq.symm
          rw [hPEq] at hLastP
          simp at hLastP
          simp [hLastP] at hNe
        | cons w t =>
          have hNe1 : (u :: rest).reverse ≠ [] := by
            simp
          have hNe2 : (w :: t) ≠ [] := by
            simp
          have hEqW : (u :: rest).reverse ++ (w :: t) = p := hEq
          have hChainAppend :
              ((u :: rest).reverse ++ (w :: t)).IsChain b.Adj := by
            rw [←hEqW] at hChainP
            exact hChainP
          have hAdjGet :=
            List.IsChain.rel_getLast_head_of_append hChainAppend hNe1 hNe2
          have hLastUEq :
              ((u :: rest).reverse).getLast hNe1 = u := by
            simp
          have hHeadWEq : (w :: t).head hNe2 = w := by
            simp
          have hAdj : b.Adj u w := by
            simpa [hLastUEq, hHeadWEq] using hAdjGet
          have hNodupApp : ((u :: rest).reverse ++ (w :: t)).Nodup := by
            rw [←hEqW] at hNodupP
            exact hNodupP
          have hDisj :=
            (List.nodup_append.mp hNodupApp).2.2
          have hMemW : w ∈ (w :: t) := by
            simp
          have hNotPrefix : w ∉ (u :: rest).reverse := by
            intro hMemPre
            exact hDisj w hMemPre w hMemW rfl
          have hNotMem : w ∉ (u :: rest) :=
            fun hMem => hNotPrefix (List.mem_reverse.mpr hMem)
          have hRevEq : (w :: u :: rest).reverse =
              (u :: rest).reverse ++ [w] :=
            List.reverse_cons
          have hPrefix' : (w :: u :: rest).reverse <+: p := by
            refine ⟨t, ?_⟩
            rw [hRevEq, List.append_assoc, List.singleton_append, hEq]
          have hLenEq : (w :: u :: rest).length =
              (u :: rest).length + 1 := by
            simp
          have hLen' : p.length + 1 ≤ (w :: u :: rest).length + f := by
            omega
          have hHead' : (w :: u :: rest).reverse.head? = some x := by
            rw [hRevEq, List.head?_append, hHead]
            simp
          have hRecMem : p ∈ extend b y f (w :: u :: rest) :=
            ih (w :: u :: rest) hPrefix' hLen' hHead'
          have hOr : b.Edge u w ∨ b.Edge w u := hAdj
          have hAdjB : (decide (b.Edge u w) ||
              decide (b.Edge w u)) = true := by
            cases hOr with
            | inl hE =>
              simp [decide_eq_true hE]
            | inr hE =>
              simp [decide_eq_true hE]
          have hNotContains : ¬(((u :: rest).contains w) = true) :=
            fun hC => hNotMem (List.contains_iff_mem.mp hC)
          have hContainsFalse : ((u :: rest).contains w) = false :=
            Bool.eq_false_iff.mpr hNotContains
          have hNotTrue : (!((u :: rest).contains w)) = true := by
            rw [hContainsFalse]
            exact Bool.not_false
          have hIfMem : p ∈ (if ((decide (b.Edge u w) ||
              decide (b.Edge w u)) &&
              !((u :: rest).contains w)) then
              extend b y f (w :: u :: rest) else []) := by
            simp [hRecMem, hOr, hNotMem]
          have hFlatMem : p ∈ (List.finRange n).flatMap (fun w =>
              if ((decide (b.Edge u w) ||
              decide (b.Edge w u)) &&
              !((u :: rest).contains w)) then
              extend b y f (w :: u :: rest) else []) := by
            exact List.mem_flatMap.mpr
              ⟨w, List.mem_finRange w, hIfMem⟩
          simpa [extend, hFalse] using hFlatMem

/-- **O3.** With fuel $n + 1$, the enumeration from the prefix `[x]` lists exactly the paths of
the skeleton from $x$ to $y$. -/
theorem mem_extend_iff (x y : Fin n) (p : List (Fin n)) :
    p ∈ extend b y (n + 1) [x] ↔ b.IsPath x y p := by
  constructor
  · intro hMem
    have hNodup : ([x] : List (Fin n)).Nodup := by
      simp
    have hChain : ([x] : List (Fin n)).reverse.IsChain b.Adj := by
      simp
    have hHead : ([x] : List (Fin n)).reverse.head? = some x := by
      simp
    exact bb_o_extend_sound b y x (n + 1) [x] hNodup hChain hHead p hMem
  · intro hPath
    have hPathC := hPath
    simp only [BayesNet.IsPath] at hPathC
    obtain ⟨hNodupP, _, hHeadP, _⟩ := hPathC
    have hCardLe : p.length ≤ Fintype.card (Fin n) :=
      List.Nodup.length_le_card hNodupP
    have hCardEq : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hLenP : p.length ≤ n := by
      simpa [hCardEq] using hCardLe
    have hLen : p.length + 1 ≤ ([x] : List (Fin n)).length + (n + 1) := by
      simp
      omega
    have hHead : ([x] : List (Fin n)).reverse.head? = some x := by
      simp
    have hPrefix : ([x] : List (Fin n)).reverse <+: p := by
      have hRevEq : ([x] : List (Fin n)).reverse = [x] := by
        simp
      rw [hRevEq]
      cases p with
      | nil =>
        simp at hHeadP
      | cons hd tl =>
        simp at hHeadP
        subst hHeadP
        exact ⟨tl, by simp⟩
    exact bb_o_extend_complete b y x (n + 1) [x] p hPath hPrefix hLen hHead

private theorem bb_o_pathBlockedB_iff {α : Type*} {n : ℕ}
    (b : BayesNet α n) (Z : Finset (Fin n)) (p : List (Fin n)) :
    pathBlockedB b Z p = true ↔
      b.PathBlocked (↑Z : Set (Fin n)) p := by
  induction p with
  | nil =>
    simp [pathBlockedB]
    intro hPB
    simp only [BayesNet.PathBlocked] at hPB
    obtain ⟨i, hLt, _⟩ := hPB
    simp at hLt
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp [pathBlockedB]
      intro hPB
      simp only [BayesNet.PathBlocked] at hPB
      obtain ⟨i, hLt, _⟩ := hPB
      simp at hLt
    | cons hd2 tl2 =>
      cases tl2 with
      | nil =>
        simp [pathBlockedB]
        intro hPB
        simp only [BayesNet.PathBlocked] at hPB
        obtain ⟨i, hLt, _⟩ := hPB
        simp at hLt
      | cons hd3 tl3 =>
        have hPBiff : b.PathBlocked (↑Z : Set (Fin n))
            (hd :: hd2 :: hd3 :: tl3) ↔
            b.BlockedAt (↑Z : Set (Fin n)) hd hd2 hd3 ∨
            b.PathBlocked (↑Z : Set (Fin n)) (hd2 :: hd3 :: tl3) := by
          constructor
          · intro hPB
            simp only [BayesNet.PathBlocked] at hPB
            obtain ⟨i, hLt, hB⟩ := hPB
            cases i with
            | zero =>
              exact Or.inl (by simpa using hB)
            | succ j =>
              have hLtT : j + 2 < (hd2 :: hd3 :: tl3).length := by
                simpa using hLt
              have hBT : b.BlockedAt (↑Z : Set (Fin n))
                  (hd2 :: hd3 :: tl3)[j]
                  (hd2 :: hd3 :: tl3)[j + 1]
                  (hd2 :: hd3 :: tl3)[j + 2] := by
                simpa using hB
              exact Or.inr ⟨j, hLtT, hBT⟩
          · intro hOr
            cases hOr with
            | inl hHead =>
              have hLt0 : 0 + 2 < (hd :: hd2 :: hd3 :: tl3).length := by
                simp
              have hB0 : b.BlockedAt (↑Z : Set (Fin n))
                  (hd :: hd2 :: hd3 :: tl3)[0]
                  (hd :: hd2 :: hd3 :: tl3)[1]
                  (hd :: hd2 :: hd3 :: tl3)[2] := by
                simpa using hHead
              exact ⟨0, hLt0, hB0⟩
            | inr hTail =>
              simp only [BayesNet.PathBlocked] at hTail
              obtain ⟨j, hLtT, hBT⟩ := hTail
              have hLtP : j + 1 + 2 <
                  (hd :: hd2 :: hd3 :: tl3).length := by
                simpa using hLtT
              have hBP : b.BlockedAt (↑Z : Set (Fin n))
                  (hd :: hd2 :: hd3 :: tl3)[j + 1]
                  (hd :: hd2 :: hd3 :: tl3)[j + 1 + 1]
                  (hd :: hd2 :: hd3 :: tl3)[j + 1 + 2] := by
                simpa using hBT
              exact ⟨j + 1, hLtP, hBP⟩
        simp [pathBlockedB, hPBiff, blockedB_iff b Z hd hd2 hd3, ih]

/-- **O4.** The oracle decides d-separation of two nodes: `dsepB b x y Z` holds iff $Z$
d-separates $\{x\}$ from $\{y\}$. -/
theorem dsepB_iff (x y : Fin n) (Z : Finset (Fin n)) :
    dsepB b x y Z = true ↔ b.DSeparated {x} {y} (Z : Set (Fin n)) := by
  have hAll : dsepB b x y Z = true ↔
      ∀ p ∈ extend b y (n + 1) [x], pathBlockedB b Z p = true := by
    simp [dsepB, List.all_eq_true]
  have hDsep : b.DSeparated {x} {y} (↑Z : Set (Fin n)) ↔
      ∀ p, b.IsPath x y p → b.PathBlocked (↑Z : Set (Fin n)) p := by
    simp [BayesNet.DSeparated]
  rw [hAll, hDsep]
  constructor
  · intro hAll p hPath
    have hMem : p ∈ extend b y (n + 1) [x] :=
      (mem_extend_iff b x y p).mpr hPath
    have hPBTrue : pathBlockedB b Z p = true := hAll p hMem
    exact (bb_o_pathBlockedB_iff b Z p).mp hPBTrue
  · intro hDsep p hMem
    have hPath : b.IsPath x y p :=
      (mem_extend_iff b x y p).mp hMem
    have hPB : b.PathBlocked (↑Z : Set (Fin n)) p := hDsep p hPath
    exact (bb_o_pathBlockedB_iff b Z p).mpr hPB

end Oracle

/-! ### Shachter (1998), Fig. 4a -/

/-- Shachter (1998), Fig. 4a, relabeled in topological order (source nodes 1, 3, 2, 6, 5, 4
become `0, …, 5`): the edges are `0 → 2`, `1 → 2`, `1 → 3`, `2 → 4`, `3 → 4`, `0 → 5` and
`4 → 5`. Only the parent sets matter here; every table is a point mass. -/
noncomputable def fig4aNet : BayesNet Bool 6 where
  pa k := Finset.univ.filter fun i : Fin k =>
    i.val ∈ ([[], [], [0, 1], [1], [2, 3], [0, 4]] : List (List ℕ)).getD k.val []
  cpt _ _ := StdSimplex.single true

private noncomputable def bb_r3_stepB (K : Finset (Fin 6))
    (u v : Fin 6 × BallDir) : Bool :=
  match u, v with
  | (j, .fromChild), (x, .fromChild) =>
    !decide (j ∈ K) && decide (fig4aNet.Edge x j)
  | (j, .fromChild), (x, .fromParent) =>
    !decide (j ∈ K) && decide (fig4aNet.Edge j x)
  | (j, .fromParent), (x, .fromChild) =>
    decide (j ∈ K) && decide (fig4aNet.Edge x j)
  | (j, .fromParent), (x, .fromParent) =>
    !decide (j ∈ K) && decide (fig4aNet.Edge j x)

private theorem bb_r3_mem_parentList {α : Type*} {n : ℕ}
    (b : BayesNet α n) (j i : Fin n) :
    i ∈ b.parentList j ↔ b.Edge i j := by
  have hcomp (pf : ∀ a₁ a₂ : List (Fin j.val),
      (List.isSetoid (Fin j.val)) a₁ a₂ →
        (a₁.map (Fin.castLE j.isLt.le)).insertionSort (· ≤ ·) =
          (a₂.map (Fin.castLE j.isLt.le)).insertionSort (· ≤ ·)) :
      Quot.liftOn (↑((b.pa j).toList) : Multiset (Fin j.val))
        (fun l : List (Fin j.val) =>
          (l.map (Fin.castLE j.isLt.le)).insertionSort (· ≤ ·)) pf =
        (((b.pa j).toList.map (Fin.castLE j.isLt.le)).insertionSort (· ≤ ·)) :=
    Quot.liftOn_mk _ _ _
  unfold BayesNet.parentList
  rw [(Finset.coe_toList (b.pa j)).symm, hcomp, List.mem_insertionSort,
    List.mem_map]
  simp only [Finset.mem_toList]
  constructor
  · rintro ⟨a, ha, heq⟩
    have hval : i.val = a.val := by
      have h := Fin.val_castLE j.isLt.le a
      rw [heq] at h
      exact h
    have hlt : i.val < j.val := by
      rw [hval]
      exact a.isLt
    refine ⟨hlt, ?_⟩
    have heq2 : (⟨i.val, hlt⟩ : Fin j.val) = a := Fin.ext hval
    rw [heq2]
    exact ha
  · rintro ⟨h, ha⟩
    refine ⟨⟨i.val, h⟩, ha, ?_⟩
    apply Fin.ext
    rw [Fin.val_castLE]

private theorem bb_r3_mem_childTable {α : Type*} {n : ℕ}
    (b : BayesNet α n) (i j : Fin n) :
    j ∈ b.childTable[i] ↔ b.Edge i j := by
  have vmem : ∀ (xs : Vector (List (Fin n)) n) (p i₀ : Fin n) (c : Fin n)
      (x : List (Fin n)),
      c ∈ ((xs.set p x p.isLt)[i₀]) ↔
        (p = i₀ ∧ c ∈ x) ∨ (p ≠ i₀ ∧ c ∈ xs[i₀]) := by
    intro xs p i₀ c x
    change c ∈ ((xs.set p x p.isLt)[i₀.val]'i₀.isLt) ↔
      (p = i₀ ∧ c ∈ x) ∨ (p ≠ i₀ ∧ c ∈ (xs[i₀.val]'i₀.isLt))
    rw [Vector.getElem_set]
    by_cases h : p = i₀
    · subst h
      simp
    · have hne : p.val ≠ i₀.val := fun he => h (Fin.ext_iff.mpr he)
      simp [h, hne]
  have inner : ∀ (k : Fin n) (ps : List (Fin n))
      (ch : Vector (List (Fin n)) n) (i₀ c : Fin n),
      c ∈ (((ps.foldr (fun (i : Fin n) ch => ch.set i (k :: ch[i]) i.isLt)
        ch))[i₀]) ↔ (c = k ∧ i₀ ∈ ps) ∨ c ∈ ch[i₀] := by
    intro k ps
    induction ps with
    | nil =>
      intro ch i₀ c
      simp
    | cons p ps ih =>
      intro ch i₀ c
      simp only [List.foldr_cons]
      rw [vmem]
      have h1 := ih ch p c
      have h2 := ih ch i₀ c
      simp only [List.mem_cons]
      constructor
      · rintro (⟨hp, rfl | hc⟩ | ⟨hnp, hc⟩)
        · exact Or.inl ⟨rfl, Or.inl hp.symm⟩
        · rcases h1.mp hc with (⟨rfl, hpmem⟩ | hch)
          · have hps : i₀ ∈ ps := by
              rw [← hp]
              exact hpmem
            exact Or.inl ⟨rfl, Or.inr hps⟩
          · have hch2 : c ∈ ch[i₀] := by
              subst hp
              exact hch
            exact Or.inr hch2
        · rcases h2.mp hc with (⟨hc1, hc2⟩ | hc')
          · exact Or.inl ⟨hc1, Or.inr hc2⟩
          · exact Or.inr hc'
      · rintro (⟨hc1, rfl | hps⟩ | hc)
        · exact Or.inl ⟨rfl, Or.inl hc1⟩
        · by_cases h : p = i₀
          · exact Or.inl ⟨h, Or.inl hc1⟩
          · exact Or.inr ⟨h, h2.mpr (Or.inl ⟨hc1, hps⟩)⟩
        · by_cases h : p = i₀
          · subst h
            exact Or.inl ⟨rfl, Or.inr (h2.mpr (Or.inr hc))⟩
          · exact Or.inr ⟨h, h2.mpr (Or.inr hc)⟩
  have outer : ∀ (ks : List (Fin n)) (ch : Vector (List (Fin n)) n)
      (i₀ c : Fin n),
      c ∈ (((ks.foldr (fun (k : Fin n) ch =>
        ((b.parentList k).foldr
          (fun (i : Fin n) ch => ch.set i (k :: ch[i]) i.isLt) ch)) ch))[i₀]) ↔
        (∃ k' ∈ ks, c = k' ∧ i₀ ∈ b.parentList k') ∨ c ∈ ch[i₀] := by
    intro ks
    induction ks with
    | nil =>
      intro ch i₀ c
      simp
    | cons k ks ih =>
      intro ch i₀ c
      simp only [List.foldr_cons, inner, ih, List.mem_cons]
      constructor
      · rintro (⟨hc0, hq⟩ | (⟨k', hm, hc, hq⟩ | hc))
        · exact Or.inl ⟨k, Or.inl rfl, hc0, hq⟩
        · exact Or.inl ⟨k', Or.inr hm, hc, hq⟩
        · exact Or.inr hc
      · rintro (⟨k', rfl | hm, hc, hq⟩ | hc)
        · exact Or.inl ⟨hc, hq⟩
        · exact Or.inr (Or.inl ⟨k', hm, hc, hq⟩)
        · exact Or.inr (Or.inr hc)
  have h := outer (List.finRange n) (Vector.replicate n []) i j
  unfold BayesNet.childTable
  constructor
  · intro hm
    rcases h.mp hm with (⟨k', _, hc, hq⟩ | hempty)
    · rw [hc]
      exact (bb_r3_mem_parentList b k' i).mp hq
    · have hempty2 : j ∈ ((Vector.replicate n [])[i.val]'i.isLt) := hempty
      rw [Vector.getElem_replicate] at hempty2
      simp at hempty2
  · intro he
    have hq : i ∈ b.parentList j := (bb_r3_mem_parentList b j i).mpr he
    exact h.mpr (Or.inl ⟨j, List.mem_finRange j, rfl, hq⟩)

private theorem bb_r3_next_fc_out {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (m : Fin n) (hm : m ∉ K)
    (x : Fin n) (d : BallDir) :
    (x, d) ∈ b.ballNext K (m, BallDir.fromChild) ↔
      (d = BallDir.fromChild ∧ b.Edge x m) ∨
        (d = BallDir.fromParent ∧ b.Edge m x) := by
  simp only [BayesNet.ballNext, BayesNet.ballNextWith]
  rw [ite_eq_right hm, List.mem_append]
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨a, hamem, hax, hdd⟩ | ⟨a, hamem, hax, hdd⟩)
    · have he : b.Edge x m := by
        rw [← hax]
        exact (bb_r3_mem_parentList b m a).mp hamem
      exact Or.inl ⟨hdd.symm, he⟩
    · have he : b.Edge m x := by
        rw [← hax]
        exact (bb_r3_mem_childTable b m a).mp hamem
      exact Or.inr ⟨hdd.symm, he⟩
  · rintro (⟨rfl, he⟩ | ⟨rfl, he⟩)
    · exact Or.inl ⟨x, (bb_r3_mem_parentList b m x).mpr he, rfl, rfl⟩
    · exact Or.inr ⟨x, (bb_r3_mem_childTable b m x).mpr he, rfl, rfl⟩

private theorem bb_r3_next_fc_in {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (m : Fin n) (hm : m ∈ K)
    (x : Fin n) (d : BallDir) :
    (x, d) ∈ b.ballNext K (m, BallDir.fromChild) ↔ False := by
  simp only [BayesNet.ballNext, BayesNet.ballNextWith]
  rw [ite_eq_left hm]
  simp

private theorem bb_r3_next_fp_in {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (m : Fin n) (hm : m ∈ K)
    (x : Fin n) (d : BallDir) :
    (x, d) ∈ b.ballNext K (m, BallDir.fromParent) ↔
      d = BallDir.fromChild ∧ b.Edge x m := by
  simp only [BayesNet.ballNext, BayesNet.ballNextWith]
  rw [ite_eq_left hm]
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, hamem, hax, hdd⟩
    have he : b.Edge x m := by
      rw [← hax]
      exact (bb_r3_mem_parentList b m a).mp hamem
    exact ⟨hdd.symm, he⟩
  · rintro ⟨rfl, he⟩
    exact ⟨x, (bb_r3_mem_parentList b m x).mpr he, rfl, rfl⟩

private theorem bb_r3_next_fp_out {α : Type*} {n : ℕ}
    (b : BayesNet α n) (K : Finset (Fin n)) (m : Fin n) (hm : m ∉ K)
    (x : Fin n) (d : BallDir) :
    (x, d) ∈ b.ballNext K (m, BallDir.fromParent) ↔
      d = BallDir.fromParent ∧ b.Edge m x := by
  simp only [BayesNet.ballNext, BayesNet.ballNextWith]
  rw [ite_eq_right hm]
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, hamem, hax, hdd⟩
    have he : b.Edge m x := by
      rw [← hax]
      exact (bb_r3_mem_childTable b m a).mp hamem
    exact ⟨hdd.symm, he⟩
  · rintro ⟨rfl, he⟩
    exact ⟨x, (bb_r3_mem_childTable b m x).mpr he, rfl, rfl⟩

private theorem bb_r3_mem_ballNext_iff (K : Finset (Fin 6))
    (u v : Fin 6 × BallDir) :
    v ∈ fig4aNet.ballNext K u ↔ bb_r3_stepB K u v = true := by
  obtain ⟨j, du⟩ := u
  obtain ⟨x, dx⟩ := v
  cases du with
  | fromChild =>
    cases dx with
    | fromChild =>
      by_cases hm : j ∈ K
      · rw [bb_r3_next_fc_in _ _ _ hm]
        simp only [bb_r3_stepB]
        simp [hm]
      · rw [bb_r3_next_fc_out _ _ _ hm]
        simp only [bb_r3_stepB]
        simp [hm]
    | fromParent =>
      by_cases hm : j ∈ K
      · rw [bb_r3_next_fc_in _ _ _ hm]
        simp only [bb_r3_stepB]
        simp [hm]
      · rw [bb_r3_next_fc_out _ _ _ hm]
        simp only [bb_r3_stepB]
        simp [hm]
  | fromParent =>
    cases dx with
    | fromChild =>
      by_cases hm : j ∈ K
      · rw [bb_r3_next_fp_in _ _ _ hm]
        simp only [bb_r3_stepB]
        simp [hm]
      · rw [bb_r3_next_fp_out _ _ _ hm]
        simp only [bb_r3_stepB]
        simp [hm]
    | fromParent =>
      by_cases hm : j ∈ K
      · rw [bb_r3_next_fp_in _ _ _ hm]
        simp only [bb_r3_stepB]
        simp [hm]
      · rw [bb_r3_next_fp_out _ _ _ hm]
        simp only [bb_r3_stepB]
        simp [hm]

private def bb_r3_allStates : List (Fin 6 × BallDir) :=
  (List.finRange 6).flatMap fun j =>
    [(j, BallDir.fromChild), (j, BallDir.fromParent)]

private theorem bb_r3_mem_allStates (s : Fin 6 × BallDir) :
    s ∈ bb_r3_allStates := by
  obtain ⟨j, d⟩ := s
  cases d with
  | fromChild =>
    simp only [bb_r3_allStates, List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, by simp⟩
  | fromParent =>
    simp only [bb_r3_allStates, List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, by simp⟩

private noncomputable def bb_r3_layerB (K : Finset (Fin 6))
    (seen : List (Fin 6 × BallDir)) : List (Fin 6 × BallDir) :=
  bb_r3_allStates.filter fun v =>
    !decide (v ∈ seen) && seen.any (fun u => bb_r3_stepB K u v)

private theorem bb_r3_mem_layerB (K : Finset (Fin 6))
    (seen : List (Fin 6 × BallDir)) (v : Fin 6 × BallDir) :
    v ∈ bb_r3_layerB K seen ↔
      v ∈ bb_r3_allStates ∧ v ∉ seen ∧
        ∃ u, u ∈ seen ∧ bb_r3_stepB K u v = true := by
  simp only [bb_r3_layerB, List.mem_filter, Bool.and_eq_true,
    List.any_eq_true]
  have hdec : ((!decide (v ∈ seen)) = true) ↔ v ∉ seen := by
    constructor
    · intro h hc
      simp [hc] at h
    · intro h
      simp [h]
  rw [hdec]

private noncomputable def bb_r3_closeB (K : Finset (Fin 6)) :
    Nat → List (Fin 6 × BallDir) → List (Fin 6 × BallDir)
  | 0, seen => seen
  | n + 1, seen => bb_r3_closeB K n (seen ++ bb_r3_layerB K seen)

private noncomputable def bb_r3_reachB (K : Finset (Fin 6)) (f : Nat)
    (u v : Fin 6 × BallDir) : Bool :=
  decide (v ∈ bb_r3_closeB K f [u])

private theorem bb_r3_closeB_seen_mono (K : Finset (Fin 6)) (f : Nat)
    (seen seen' : List (Fin 6 × BallDir)) (v : Fin 6 × BallDir)
    (h : ∀ x, x ∈ seen → x ∈ seen')
    (hm : v ∈ bb_r3_closeB K f seen) :
    v ∈ bb_r3_closeB K f seen' := by
  induction f generalizing seen seen' v with
  | zero =>
    simp only [bb_r3_closeB] at hm ⊢
    exact h v hm
  | succ n ih =>
    simp only [bb_r3_closeB] at hm ⊢
    have hsub : ∀ x, x ∈ seen ++ bb_r3_layerB K seen →
        x ∈ seen' ++ bb_r3_layerB K seen' := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append.mpr (Or.inl (h x hx))
      · obtain ⟨hall, hnot, u, hu, hstep⟩ :=
          (bb_r3_mem_layerB K seen x).mp hx
        by_cases hx' : x ∈ seen'
        · exact List.mem_append.mpr (Or.inl hx')
        · exact List.mem_append.mpr (Or.inr
            ((bb_r3_mem_layerB K seen' x).mpr
              ⟨hall, hx', u, h u hu, hstep⟩))
    exact ih _ _ _ hsub hm

private theorem bb_r3_closeB_fuel_mono (K : Finset (Fin 6)) (f g : Nat)
    (hfg : f ≤ g) (seen : List (Fin 6 × BallDir)) (v : Fin 6 × BallDir)
    (hm : v ∈ bb_r3_closeB K f seen) :
    v ∈ bb_r3_closeB K g seen := by
  induction g, hfg using Nat.le_induction with
  | base => exact hm
  | succ n _ ih =>
    have hsub : ∀ x, x ∈ seen → x ∈ seen ++ bb_r3_layerB K seen :=
      fun x hx => List.mem_append.mpr (Or.inl hx)
    have hmem : v ∈ bb_r3_closeB K n (seen ++ bb_r3_layerB K seen) :=
      bb_r3_closeB_seen_mono K n _ _ _ hsub ih
    simp only [bb_r3_closeB]
    exact hmem

private theorem bb_r3_closeB_base_mem (K : Finset (Fin 6)) (f : Nat)
    (u : Fin 6 × BallDir) : u ∈ bb_r3_closeB K f [u] := by
  induction f with
  | zero =>
    simp only [bb_r3_closeB, List.mem_singleton]
  | succ n ih =>
    simp only [bb_r3_closeB]
    have hsub : ∀ x, x ∈ [u] → x ∈ [u] ++ bb_r3_layerB K [u] :=
      fun x hx => List.mem_append.mpr (Or.inl hx)
    exact bb_r3_closeB_seen_mono K n _ _ _ hsub ih

private theorem bb_r3_closeB_sound (K : Finset (Fin 6)) (f : Nat)
    (seen : List (Fin 6 × BallDir)) (u : Fin 6 × BallDir)
    (hall : ∀ s, s ∈ seen →
      Relation.ReflTransGen (fun a b => b ∈ fig4aNet.ballNext K a) u s)
    (v : Fin 6 × BallDir) (hm : v ∈ bb_r3_closeB K f seen) :
    Relation.ReflTransGen (fun a b => b ∈ fig4aNet.ballNext K a) u v := by
  induction f generalizing seen v with
  | zero =>
    simp only [bb_r3_closeB] at hm
    exact hall v hm
  | succ n ih =>
    simp only [bb_r3_closeB] at hm
    have hall' : ∀ s, s ∈ seen ++ bb_r3_layerB K seen →
        Relation.ReflTransGen (fun a b => b ∈ fig4aNet.ballNext K a) u s := by
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact hall s hs
      · obtain ⟨_, _, w, hw, hstep⟩ :=
          (bb_r3_mem_layerB K seen s).mp hs
        have hball : s ∈ fig4aNet.ballNext K w :=
          (bb_r3_mem_ballNext_iff K w s).mpr hstep
        exact (hall w hw).tail hball
    exact ih _ hall' _ hm

private theorem bb_r3_closed_mem_layer (K : Finset (Fin 6))
    (seen : List (Fin 6 × BallDir))
    (hempty : bb_r3_layerB K seen = []) (u v : Fin 6 × BallDir)
    (hu : u ∈ seen) (hstep : bb_r3_stepB K u v = true) :
    v ∈ seen := by
  by_cases hv : v ∈ seen
  · exact hv
  · have hmem : v ∈ bb_r3_layerB K seen :=
      (bb_r3_mem_layerB K seen v).mpr
        ⟨bb_r3_mem_allStates v, hv, u, hu, hstep⟩
    rw [hempty] at hmem
    simp at hmem

private theorem bb_r3_mem_closed_of_rtc (K : Finset (Fin 6))
    (seen : List (Fin 6 × BallDir))
    (hclosed : ∀ a b : Fin 6 × BallDir, a ∈ seen →
      bb_r3_stepB K a b = true → b ∈ seen)
    (u v : Fin 6 × BallDir) (hu : u ∈ seen)
    (h : Relation.ReflTransGen (fun a b => b ∈ fig4aNet.ballNext K a) u v) :
    v ∈ seen := by
  induction h with
  | refl => exact hu
  | tail _ hstep ih =>
    exact hclosed _ _ ih ((bb_r3_mem_ballNext_iff K _ _).mp hstep)

private theorem bb_r3_closeB_succ_eq (K : Finset (Fin 6)) (k : Nat)
    (seen : List (Fin 6 × BallDir)) :
    bb_r3_closeB K (k + 1) seen =
      bb_r3_closeB K k seen ++ bb_r3_layerB K (bb_r3_closeB K k seen) := by
  induction k generalizing seen with
  | zero => simp only [bb_r3_closeB]
  | succ n ih =>
    simp only [bb_r3_closeB]
    exact ih _

private theorem bb_r3_closeB_mem_allStates (K : Finset (Fin 6)) (f : Nat)
    (u v : Fin 6 × BallDir) (hm : v ∈ bb_r3_closeB K f [u]) :
    v ∈ bb_r3_allStates := by
  have gen : ∀ (f : Nat) (seen : List (Fin 6 × BallDir)),
      (∀ s, s ∈ seen → s ∈ bb_r3_allStates) →
      ∀ v, v ∈ bb_r3_closeB K f seen → v ∈ bb_r3_allStates := by
    intro f seen hseen v hm
    induction f generalizing seen v with
    | zero =>
      simp only [bb_r3_closeB] at hm
      exact hseen v hm
    | succ n ih =>
      simp only [bb_r3_closeB] at hm
      have hseen' : ∀ s, s ∈ seen ++ bb_r3_layerB K seen →
          s ∈ bb_r3_allStates := by
        intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact hseen s hs
        · exact ((bb_r3_mem_layerB K seen s).mp hs).1
      exact ih _ hseen' _ hm
  have hbase : ∀ s, s ∈ [u] → s ∈ bb_r3_allStates := by
    intro s hs
    rw [List.mem_singleton] at hs
    rw [hs]
    exact bb_r3_mem_allStates u
  exact gen f [u] hbase v hm

private theorem bb_r3_closeB_complete (K : Finset (Fin 6))
    (u v : Fin 6 × BallDir)
    (h : Relation.ReflTransGen (fun a b => b ∈ fig4aNet.ballNext K a) u v) :
    v ∈ bb_r3_closeB K 12 [u] := by
  by_cases hex : ∃ i, i < 12 ∧ bb_r3_layerB K (bb_r3_closeB K i [u]) = []
  · obtain ⟨i, hi12, hempty⟩ := hex
    have hclosed : ∀ a b, a ∈ bb_r3_closeB K i [u] →
        bb_r3_stepB K a b = true → b ∈ bb_r3_closeB K i [u] :=
      fun a b ha hstep => bb_r3_closed_mem_layer K _ hempty a b ha hstep
    have hmem : v ∈ bb_r3_closeB K i [u] :=
      bb_r3_mem_closed_of_rtc K _ hclosed u v
        (bb_r3_closeB_base_mem K i u) h
    exact bb_r3_closeB_fuel_mono K i 12 (le_of_lt hi12) [u] v hmem
  · have hex' : ∀ i, i < 12 →
        bb_r3_layerB K (bb_r3_closeB K i [u]) ≠ [] :=
      fun i hi he => hex ⟨i, hi, he⟩
    have growth : ∀ n, n < 12 →
        ((bb_r3_closeB K n [u]).toFinset).card <
          ((bb_r3_closeB K (n + 1) [u]).toFinset).card := by
      intro n hn
      have hne : bb_r3_layerB K (bb_r3_closeB K n [u]) ≠ [] := hex' n hn
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨_, hnot, _⟩ := (bb_r3_mem_layerB K _ x).mp hx
      have hins : insert x (bb_r3_closeB K n [u]).toFinset ⊆
          (bb_r3_closeB K (n + 1) [u]).toFinset := by
        rw [bb_r3_closeB_succ_eq K n [u]]
        intro y hy
        simp only [Finset.mem_insert, List.mem_toFinset] at hy ⊢
        rcases hy with rfl | hy
        · exact List.mem_append.mpr (Or.inr hx)
        · exact List.mem_append.mpr (Or.inl hy)
      have hnot' : x ∉ (bb_r3_closeB K n [u]).toFinset := by
        simp only [List.mem_toFinset]
        exact hnot
      have hle := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hnot'] at hle
      omega
    have hchain : ∀ i, i ≤ 12 →
        1 + i ≤ ((bb_r3_closeB K i [u]).toFinset).card := by
      intro i
      induction i with
      | zero =>
        intro _
        have h0 : bb_r3_closeB K 0 [u] = [u] := by simp only [bb_r3_closeB]
        rw [h0]
        have hmem : u ∈ ([u]).toFinset := by simp
        have hpos := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      | succ n ih =>
        intro hi
        have hn12 : n ≤ 12 := by omega
        have hlt := growth n (by omega)
        have hle := ih hn12
        omega
    have h13 : 13 ≤ ((bb_r3_closeB K 12 [u]).toFinset).card := by
      have h := hchain 12 (le_refl 12)
      omega
    have hub : ((bb_r3_closeB K 12 [u]).toFinset).card ≤ 12 := by
      have hsub : (bb_r3_closeB K 12 [u]).toFinset ⊆ bb_r3_allStates.toFinset := by
        intro y hy
        simp only [List.mem_toFinset] at hy ⊢
        exact bb_r3_closeB_mem_allStates K 12 u y hy
      have hcard := Finset.card_le_card hsub
      have hall12 : bb_r3_allStates.toFinset.card ≤ 12 := by decide
      omega
    omega

private theorem bb_r3_reachB_correct (K : Finset (Fin 6))
    (u v : Fin 6 × BallDir) :
    bb_r3_reachB K 12 u v = true ↔
      Relation.ReflTransGen (fun a b => b ∈ fig4aNet.ballNext K a) u v := by
  simp only [bb_r3_reachB, decide_eq_true_eq]
  constructor
  · intro hm
    have hall : ∀ s, s ∈ [u] →
        Relation.ReflTransGen (fun a b => b ∈ fig4aNet.ballNext K a) u s := by
      intro s hs
      rw [List.mem_singleton] at hs
      subst hs
      exact Relation.ReflTransGen.refl
    exact bb_r3_closeB_sound K 12 [u] u hall v hm
  · intro h
    exact bb_r3_closeB_complete K u v h

private theorem bb_r3_mem_relevant_iff (j0 y : Fin 6) (K : Finset (Fin 6)) :
    y ∈ fig4aNet.bayesBallRelevant {j0} K ↔ y ∉ K ∧
      (bb_r3_reachB K 12 (j0, BallDir.fromChild) (y, BallDir.fromChild) = true ∨
        bb_r3_reachB K 12 (j0, BallDir.fromChild) (y, BallDir.fromParent) = true) := by
  simp only [BayesNet.bayesBallRelevant, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rw [fig4aNet.mem_bayesBallM_ret_iff, fig4aNet.mem_bayesBallM_ret_iff]
  simp only [BayesNet.BallReach, Finset.mem_singleton, exists_eq_left]
  rw [← bb_r3_reachB_correct, ← bb_r3_reachB_correct]

private theorem bb_r3_mem_ret_iff (j0 : Fin 6) (K : Finset (Fin 6))
    (y : Fin 6) (d : BallDir) :
    (y, d) ∈ (fig4aNet.bayesBallM {j0} K).ret ↔
      bb_r3_reachB K 12 (j0, BallDir.fromChild) (y, d) = true := by
  rw [fig4aNet.mem_bayesBallM_ret_iff]
  simp only [BayesNet.BallReach, Finset.mem_singleton, exists_eq_left]
  exact (bb_r3_reachB_correct K _ _).symm

/-- **T1.** Bayes-ball agrees with d-separation on all 672 triples `(x, y, Z)` of Fig. 4a with
`x ∉ Z` and `y ∉ Z`. -/
theorem fig4a_agree_domain : ∀ x y : Fin 6, ∀ Z : Finset (Fin 6), x ∉ Z → y ∉ Z →
    (y ∈ fig4aNet.bayesBallRelevant {x} Z ↔
      ¬ fig4aNet.DSeparated {x} {y} (Z : Set (Fin 6))) := by
  simp only [← Oracle.dsepB_iff fig4aNet]
  have hAll : ∀ x y : Fin 6, ∀ Z : Finset (Fin 6), x ∉ Z → y ∉ Z →
      decide (y ∉ Z ∧
        (bb_r3_reachB Z 12 (x, BallDir.fromChild) (y, BallDir.fromChild) = true ∨
          bb_r3_reachB Z 12 (x, BallDir.fromChild) (y, BallDir.fromParent) = true)) =
        !(Oracle.dsepB fig4aNet x y Z) := by
    decide +kernel
  intro x y Z hx hy
  rw [bb_r3_mem_relevant_iff]
  have hB := hAll x y Z hx hy
  rw [← decide_eq_true_eq (p := y ∉ Z ∧
    (bb_r3_reachB Z 12 (x, BallDir.fromChild) (y, BallDir.fromChild) = true ∨
      bb_r3_reachB Z 12 (x, BallDir.fromChild) (y, BallDir.fromParent) = true)), hB]
  cases Oracle.dsepB fig4aNet x y Z <;> decide +kernel

/-- **T2.** Fig. 4b (`J = {6}`, `K = {1, 3}` in source labels): the relevant nodes are source
nodes 4, 5 and 6, so the irrelevant nodes are 1, 2 and 3. -/
theorem fig4b_relevant : fig4aNet.bayesBallRelevant {3} {0, 1} = {3, 4, 5} := by
  ext y
  have hAll : ∀ y : Fin 6,
      decide (y ∉ ({0, 1} : Finset (Fin 6)) ∧
        (bb_r3_reachB {0, 1} 12 (3, BallDir.fromChild) (y, BallDir.fromChild) = true ∨
          bb_r3_reachB {0, 1} 12 (3, BallDir.fromChild) (y, BallDir.fromParent) = true)) =
        decide (y ∈ ({3, 4, 5} : Finset (Fin 6))) := by
    decide +kernel
  rw [bb_r3_mem_relevant_iff]
  exact decide_eq_decide.mp (hAll y)

/-- **T2.** Fig. 4b: "nodes 1 and 2 are not visited"; the ball visits source nodes 3, 4, 5
and 6. -/
theorem fig4b_visited :
    (fig4aNet.bayesBallM {3} {0, 1}).ret.image Prod.fst = {1, 3, 4, 5} := by
  ext y
  have hAll : ∀ y : Fin 6,
      decide (bb_r3_reachB {0, 1} 12 (3, BallDir.fromChild) (y, BallDir.fromChild) = true ∨
        bb_r3_reachB {0, 1} 12 (3, BallDir.fromChild) (y, BallDir.fromParent) = true) =
        decide (y ∈ ({1, 3, 4, 5} : Finset (Fin 6))) := by
    decide +kernel
  simp only [Finset.mem_image]
  have hBridge : (∃ x ∈ (fig4aNet.bayesBallM {3} {0, 1}).ret, Prod.fst x = y) ↔
      (bb_r3_reachB {0, 1} 12 (3, BallDir.fromChild) (y, BallDir.fromChild) = true ∨
        bb_r3_reachB {0, 1} 12 (3, BallDir.fromChild) (y, BallDir.fromParent) = true) := by
    constructor
    · rintro ⟨⟨a, d⟩, hmem, heq⟩
      change a = y at heq
      subst heq
      cases d
      · exact Or.inl ((bb_r3_mem_ret_iff _ _ _ _).mp hmem)
      · exact Or.inr ((bb_r3_mem_ret_iff _ _ _ _).mp hmem)
    · rintro (hmem | hmem)
      · exact ⟨(y, BallDir.fromChild), (bb_r3_mem_ret_iff _ _ _ _).mpr hmem, rfl⟩
      · exact ⟨(y, BallDir.fromParent), (bb_r3_mem_ret_iff _ _ _ _).mpr hmem, rfl⟩
  rw [hBridge]
  exact decide_eq_decide.mp (hAll y)

/-- **T3.** The boundary of the domain: an observed start node sends the ball nowhere, while
`{0}` does not d-separate `0` from `2`, since the path `[0, 2]` has no interior node. -/
theorem boundary_pin :
    fig4aNet.bayesBallRelevant {0} {0} = ∅ ∧ ¬ fig4aNet.DSeparated {0} {2} {0} := by
  constructor
  · ext y
    have hAll : ∀ y : Fin 6,
        decide (y ∉ ({0} : Finset (Fin 6)) ∧
          (bb_r3_reachB {0} 12 (0, BallDir.fromChild) (y, BallDir.fromChild) = true ∨
            bb_r3_reachB {0} 12 (0, BallDir.fromChild) (y, BallDir.fromParent) = true)) =
          false := by
      decide +kernel
    rw [bb_r3_mem_relevant_iff]
    simp only [Finset.notMem_empty]
    have hB := hAll y
    rw [← decide_eq_true_eq (p := y ∉ ({0} : Finset (Fin 6)) ∧
      (bb_r3_reachB {0} 12 (0, BallDir.fromChild) (y, BallDir.fromChild) = true ∨
        bb_r3_reachB {0} 12 (0, BallDir.fromChild) (y, BallDir.fromParent) = true)), hB]
    decide +kernel
  · intro h
    have hedge : fig4aNet.Edge 0 2 := by decide +kernel
    have hadj : fig4aNet.Adj 0 2 := Or.inl hedge
    have hchain : ([0, 2] : List (Fin 6)).IsChain fig4aNet.Adj := by
      rw [List.isChain_cons_cons]
      exact ⟨hadj, List.IsChain.singleton _⟩
    have hnodup : ([0, 2] : List (Fin 6)).Nodup := by decide +kernel
    have hpath : fig4aNet.IsPath 0 2 [0, 2] := ⟨hnodup, hchain, rfl, rfl⟩
    have hn : ¬ fig4aNet.PathBlocked ({0} : Set (Fin 6)) [0, 2] := by
      rintro ⟨i, hlen, -⟩
      change i + 2 < 2 at hlen
      omega
    exact hn (h 0 rfl 2 rfl [0, 2] hpath)

/-- **T4.** The set form on Fig. 4b: source nodes 1 and 3 d-separate source node 6 from source
node 2. -/
theorem fig4b_dSeparated :
    fig4aNet.DSeparated (({3} : Finset (Fin 6)) : Set (Fin 6))
      (({2} : Finset (Fin 6)) : Set (Fin 6)) (({0, 1} : Finset (Fin 6)) : Set (Fin 6)) := by
  have hJK : Disjoint ({3} : Finset (Fin 6)) {0, 1} := by decide +kernel
  have hLK : Disjoint ({2} : Finset (Fin 6)) {0, 1} := by decide +kernel
  rw [fig4aNet.dSeparated_iff_disjoint_bayesBallRelevant hJK hLK, fig4b_relevant]
  decide +kernel

end CSLibExtTest.MachineLearning.GraphicalModels.BayesBall
