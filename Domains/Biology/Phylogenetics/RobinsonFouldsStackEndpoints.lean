/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackEndpoint
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameSearch

/-!
# Scan every endpoint pair in the RF verifier

After projecting the raw edge list onto two normalized columns, consume one
frame of each column at every step. Reject a self-loop or an out-of-range
endpoint, even for lists containing many edges. The machine charges both
frame reads and the numeric comparisons. This stage does not check duplicates.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **The first seven stacks form the workspace of a single endpoint check.**

Source: derived here. -/
def endpointKeyView (k : Fin 10 ↪ K) : Fin 7 ↪ K where
  toFun i := k (Fin.castLE (by decide : 7 ≤ 10) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun z : Fin 10 => z.val) (k.injective h))

/-- **One step of the endpoint scan.** The two columns are on stacks 7 and 8, and stack 9 is
frame scratch. Both columns must originate from the same successful pair-list decoding.

Source: derived here. -/
noncomputable def endpointsStep (k : Fin 10 ↪ K) : Program K Bool :=
  bind (hasWord (k 7)) fun more =>
    if more then
      bind (splitFrame (k 7) (k 0) (k 9)) fun _ =>
        bind (splitFrame (k 8) (k 1) (k 9)) fun _ =>
          bind (checkEndpointWords (endpointKeyView k)) fun good =>
            if good then pure true else fail
    else pure false

/-- **Check all local endpoint conditions.** It stops with failure at the first bad pair.

Source: derived here. -/
noncomputable def endpointsScan (k : Fin 10 ↪ K) : Program K Unit := iterate (endpointsStep k)

/-- **Every decoded endpoint is distinct from its mate and within the vertex range.**

Source: derived here. -/
def EndpointsInRange (n : ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private theorem endpoints_step_cons (k : Fin 10 ↪ K) (S : Store K) (n u v : ℕ)
    (left right : List Bool)
    (hl : S (k 7) = delimit (encodeNat u) ++ left)
    (hr : S (k 8) = delimit (encodeNat v) ++ right)
    (hn : S (k 2) = encodeNat n)
    (he : ∀ i : Fin 10, i ≠ 2 → i ≠ 7 → i ≠ 8 → S (k i) = []) :
    Works (endpointsStep k) (8 * (S (k 7)).length + 3 * (S (k 8)).length +
        6 * (S (k 2)).length + 16) S
      (if u < n ∧ v < n ∧ u ≠ v then
        some (true, setTwo S (k 7) (k 8) left right) else none) := by
  let a := k 7
  let b := k 8
  let p := k 0
  let q := k 1
  let t := k 9
  let U := setTwo S a p left (encodeNat u)
  let V := setTwo U b q right (encodeNat v)
  let T := setTwo S a b left right
  let P := splitFrame a p t
  let Q := splitFrame b q t
  let R := checkEndpointWords (endpointKeyView k)
  let done (good : Bool) : Program K Bool := if good then pure true else fail
  let more (h : Bool) := if h then bind P fun _ => bind Q fun _ => bind R done else pure false
  have hne : S a ≠ [] := by rw [hl]; cases encodeNat u <;> simp [delimit]
  have hpeek : Works (hasWord a) 1 S (some (true, S)) := by
    have hp := hasWord_run a S
    cases hw : S a <;> simp_all
  have hU {i : Fin 10} (ha : i ≠ 7) (hp : i ≠ 0) : U (k i) = S (k i) := by
    simp only [U, setTwo, a, p, update_of_ne (k.injective.ne ha), update_of_ne (k.injective.ne hp)]
  have hV {i : Fin 10} (hb : i ≠ 8) (hq : i ≠ 1) : V (k i) = U (k i) := by
    simp only [V, setTwo, b, q, update_of_ne (k.injective.ne hb), update_of_ne (k.injective.ne hq)]
  have hU₈ : U b = S b := hU (by decide) (by decide)
  have hU₉ : U t = [] :=
    (hU (by decide) (by decide)).trans (he _ (by decide) (by decide) (by decide))
  have hU₁ : U q = [] :=
    (hU (by decide) (by decide)).trans (he _ (by decide) (by decide) (by decide))
  have hP : Works P ((S a).length + 2) S (some ((), U)) := by
    have h := splitFrame_run a p t (k.injective.ne (by decide)) (k.injective.ne (by decide))
        (k.injective.ne (by decide)) S (he _ (by decide) (by decide) (by decide))
    have he₀ : S p = [] := he _ (by decide) (by decide) (by decide)
    rw [show undelimit (S a) = some (encodeNat u, left) from by rw [hl, undelimit_delimit]] at h
    simpa only [Option.map_some, he₀, List.append_nil] using h
  have hQ : Works Q ((S b).length + 2) U (some ((), V)) := by
    have h := splitFrame_run b q t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) U hU₉
    have he₁ : undelimit (S b) = some (encodeNat v, right) := by rw [hr, undelimit_delimit]
    rw [hU₈, he₁] at h
    simpa only [Option.map_some, hU₁, List.append_nil] using h
  have hp0 : V p = encodeNat u := (hV (by decide) (by decide)).trans (update_self _ _ _)
  have hp1 : V q = encodeNat v := update_self _ _ _
  have hkeep {i : Fin 10} (ha : i ≠ 7) (hb : i ≠ 8) (hp : i ≠ 0) (hq : i ≠ 1) : V (k i) = S (k i) :=
    (hV hb hq).trans (hU ha hp)
  have hc : V (k 2) = S (k 2) := hkeep (by decide) (by decide) (by decide) (by decide)
  have hE (i : Fin 10) (h2 : i ≠ 2) (h7 : i ≠ 7) (h8 : i ≠ 8) (h0 : i ≠ 0) (h1 : i ≠ 1) :
      V (k i) = [] := (hkeep h7 h8 h0 h1).trans (he i h2 h7 h8)
  have hR := checkEndpointWords_run (endpointKeyView k) V u v n hp0 hp1 (hc.trans hn)
    (hE _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (hE _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (hE _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (hE _ (by decide) (by decide) (by decide) (by decide) (by decide))
  change Works R (4 * (V p).length + (V q).length + 6 * (V (k 2)).length + 10) V
    (some (decide (u < n ∧ v < n ∧ u ≠ v), setTwo V p q [] [])) at hR
  have ht : setTwo V p q [] [] = T := by
    have hpa : p ≠ a := k.injective.ne (by decide)
    have hpb : p ≠ b := k.injective.ne (by decide)
    have hqa : q ≠ a := k.injective.ne (by decide)
    have hqb : q ≠ b := k.injective.ne (by decide)
    have hba : b ≠ a := k.injective.ne (by decide)
    funext i
    by_cases hp' : i = p
    · subst i
      have hnq : p ≠ q := k.injective.ne (by decide)
      have hnil : S p = [] := he _ (by decide) (by decide) (by decide)
      simp [T, setTwo, hnq, hpa, hpb, hnil]
    by_cases hq' : i = q
    · subst i
      have hnil : S q = [] := he _ (by decide) (by decide) (by decide)
      simp [T, setTwo, hqa, hqb, hnil]
    by_cases ha' : i = a
    · subst i
      simp [T, U, V, setTwo, hba.symm, hp', hq']
    by_cases hb' : i = b
    · subst i
      simp [T, V, setTwo, hp', hq']
    simp [T, V, U, setTwo, ha', hb', hp', hq']
  rw [hp0, hp1, hc, ht] at hR
  have huLen : (encodeNat u).length ≤ (S a).length := by
    rw [hl, List.length_append, length_delimit]
    omega
  have hvLen : (encodeNat v).length ≤ (S b).length := by
    rw [hr, List.length_append, length_delimit]
    omega
  have hbnd : 1 + ((S a).length + 2 + ((S b).length + 2 +
      (4 * (encodeNat u).length + (encodeNat v).length + 6 * (S (k 2)).length + 10 + 1))) ≤
      8 * (S a).length + 3 * (S b).length + 6 * (S (k 2)).length + 16 := by omega
  change Works (bind (hasWord a) more) _ S _
  let localCost := 4 * (encodeNat u).length + (encodeNat v).length + 6 * (S (k 2)).length + 10
  by_cases H : u < n ∧ v < n ∧ u ≠ v
  · have hg : Works R localCost V (some (true, T)) := by
      simpa only [decide_eq_true H] using hR
    have h := bind_some (q := more) hpeek
      (bind_some (q := fun _ : Unit => bind Q fun _ => bind R done) hP
        (bind_some (q := fun _ : Unit => bind R done) hQ
          (bind_some (q := done) hg (pure_run true T))))
    simpa only [ite_eq_left H] using h.mono hbnd
  · have hg : Works R localCost V (some (false, T)) := by
      simpa only [decide_eq_false H] using hR
    have h := bind_some (q := more) hpeek
      (bind_some (q := fun _ : Unit => bind Q fun _ => bind R done) hP
        (bind_some (q := fun _ : Unit => bind R done) hQ
          (bind_some (q := done) hg (fail_run T))))
    simpa only [ite_eq_right H] using h.mono hbnd


open Classical in
private theorem endpointsScan_run_aux (k : Fin 10 ↪ K) (S : Store K) (n : ℕ)
    (edges : List (ℕ × ℕ)) (L R N : ℕ)
    (hl : S (k 7) = bitEncode (edges.map Prod.fst))
    (hr : S (k 8) = bitEncode (edges.map Prod.snd))
    (hn : S (k 2) = encodeNat n)
    (he : ∀ i : Fin 10, i ≠ 2 → i ≠ 7 → i ≠ 8 → S (k i) = [])
    (hL : (S (k 7)).length ≤ L) (hR : (S (k 8)).length ≤ R) (hN : (S (k 2)).length ≤ N) :
    Works (endpointsScan k) ((edges.length + 1) * (8 * L + 3 * R + 6 * N + 16)) S
      (if EndpointsInRange n edges then some ((), setTwo S (k 7) (k 8) [] []) else none) := by
  let C := 8 * L + 3 * R + 6 * N + 16
  induction edges generalizing S with
  | nil =>
    have hl' : S (k 7) = [] := hl
    have hr' : S (k 8) = [] := hr
    have hpeek : Works (hasWord (k 7)) 1 S (some (false, S)) := by
      simpa [hl'] using hasWord_run (k 7) S
    let cont (more : Bool) := if more then
      bind (splitFrame (k 7) (k 0) (k 9)) fun _ =>
        bind (splitFrame (k 8) (k 1) (k 9)) fun _ =>
          bind (checkEndpointWords (endpointKeyView k)) fun good => if good then pure true else fail
      else pure false
    have hstep : Works (endpointsStep k) 2 S (some (false, S)) := by
      exact bind_some (q := cont) hpeek (pure_run false S)
    have hs : setTwo S (k 7) (k 8) [] [] = S := by
      have h₁ : update S (k 7) [] = S := by rw [← hl', update_eq_self]
      have h₂ : update S (k 8) [] = S := by rw [← hr', update_eq_self]
      rw [setTwo, h₁, h₂]
    have hc : 2 ≤ C := by dsimp [C]; omega
    have ht := (repeat_stop hstep).mono hc
    simpa only [endpointsScan, EndpointsInRange, List.length_nil, Nat.zero_add, Nat.one_mul,
      List.not_mem_nil, false_implies, implies_true, ite_true, hs] using ht
  | cons uv edges ih =>
    obtain ⟨u, v⟩ := uv
    let l := bitEncode (edges.map Prod.fst)
    let r := bitEncode (edges.map Prod.snd)
    let T := setTwo S (k 7) (k 8) l r
    have hl' : S (k 7) = delimit (encodeNat u) ++ l := hl
    have hr' : S (k 8) = delimit (encodeNat v) ++ r := hr
    have hc : 8 * (S (k 7)).length + 3 * (S (k 8)).length +
        6 * (S (k 2)).length + 16 ≤ C := by
      dsimp only [C]
      omega
    have hstep := (endpoints_step_cons k S n u v l r hl' hr' hn he).mono hc
    have hpred : EndpointsInRange n ((u, v) :: edges) ↔
        (u < n ∧ v < n ∧ u ≠ v) ∧ EndpointsInRange n edges := by
      simp only [EndpointsInRange, List.mem_cons, forall_eq_or_imp]
    have hlen : ((u, v) :: edges).length + 1 = 1 + (edges.length + 1) := by
      simp only [List.length_cons]
      omega
    have ht0 : C ≤ (((u, v) :: edges).length + 1) * C := calc
      C = 1 * C := (Nat.one_mul C).symm
      _ ≤ (((u, v) :: edges).length + 1) * C := Nat.mul_le_mul_right _ (by omega)
    by_cases hGood : u < n ∧ v < n ∧ u ≠ v
    · have hstep' : Works (endpointsStep k) C S (some (true, T)) := by
        simpa only [ite_eq_left hGood] using hstep
      have hT {i : Fin 10} (h7 : i ≠ 7) (h8 : i ≠ 8) : T (k i) = S (k i) := by
        simp only [T, setTwo, update_of_ne (k.injective.ne h7), update_of_ne (k.injective.ne h8)]
      have hlT : T (k 7) = l := by
        simp only [T, setTwo, update_of_ne (k.injective.ne (by decide : (7 : Fin 10) ≠ 8)),
          update_self]
      have hrT : T (k 8) = r := by simp only [T, setTwo, update_self]
      have hLT : (T (k 7)).length ≤ L := by
        rw [hlT]
        rw [hl', List.length_append] at hL
        omega
      have hRT : (T (k 8)).length ≤ R := by
        rw [hrT]
        rw [hr', List.length_append] at hR
        omega
      have hnT := hT (by decide : (2 : Fin 10) ≠ 7) (by decide : (2 : Fin 10) ≠ 8)
      have hrec := ih T hlT hrT (hnT.trans hn)
        (fun i h₂ h₇ h₈ => (hT h₇ h₈).trans (he i h₂ h₇ h₈)) hLT hRT
        (by rw [hnT]; exact hN)
      have hfinal : setTwo T (k 7) (k 8) [] [] = setTwo S (k 7) (k 8) [] [] := by
        have hab : k 7 ≠ k 8 := k.injective.ne (by decide)
        funext j
        by_cases h₇ : j = k 7
        · subst j
          simp [setTwo, hab]
        by_cases h₈ : j = k 8
        · subst j
          simp [setTwo]
        simp [setTwo, T, h₇, h₈]
      rw [hfinal] at hrec
      have hTime : C + (edges.length + 1) * C = (((u, v) :: edges).length + 1) * C := by
        rw [hlen]
        simpa only [Nat.one_mul] using (Nat.add_mul 1 (edges.length + 1) C).symm
      have hh := repeat_more hstep' hrec
      change Works (endpointsScan k) (C + (edges.length + 1) * C) S
        (if EndpointsInRange n edges then some ((), setTwo S (k 7) (k 8) [] []) else none) at hh
      rw [hTime] at hh
      have hRest := hpred.trans (and_iff_right hGood)
      simpa only [hRest] using hh
    · have hstep' : Works (endpointsStep k) C S none := by
        simpa only [ite_eq_right hGood] using hstep
      have hout := (repeat_fail hstep').mono ht0
      simpa only [endpointsScan, hpred, hGood, false_and, ite_false] using hout

open Classical in
/-- **Actual bounded check of every decoded endpoint pair.** The canonical columns from the
pair-list decoder are consumed. Scratch and the vertex count are unchanged on success.

Source: derived here. -/
theorem endpointsScan_run (k : Fin 10 ↪ K) (S : Store K) (n : ℕ) (edges : List (ℕ × ℕ))
    (hl : S (k 7) = bitEncode (edges.map Prod.fst))
    (hr : S (k 8) = bitEncode (edges.map Prod.snd)) (hn : S (k 2) = encodeNat n)
    (he : ∀ i : Fin 10, i ≠ 2 → i ≠ 7 → i ≠ 8 → S (k i) = []) :
    Works (endpointsScan k) ((edges.length + 1) * (8 * (S (k 7)).length +
        3 * (S (k 8)).length + 6 * (S (k 2)).length + 16)) S
      (if EndpointsInRange n edges then some ((), setTwo S (k 7) (k 8) [] []) else none) :=
  endpointsScan_run_aux k S n edges _ _ _ hl hr hn he le_rfl le_rfl le_rfl

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
