/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackEdgeKey
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameSearch

/-!
# Write the canonical edge keys of a pair-column table

Read one normalized value from each column. Each undirected key is framed
onto a reversed accumulator. Reversing that accumulator at the end restores
input order, without dropping repeated keys before the duplicate check.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Use the first six stacks for the key of a single edge.**

Source: derived here. -/
def edgeKeyStacks (k : Fin 10 ↪ K) : Fin 6 ↪ K where
  toFun i := k (Fin.castLE (by decide : 6 ≤ 10) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 10 => j.val) (k.injective h))

/-- **Emit one normalized framed edge key into the reversed accumulator.**

Source: derived here. -/
noncomputable def edgeKeyListStep (k : Fin 10 ↪ K) : Program K Bool :=
  bind (hasWord (k 6)) fun more =>
    if more then
      bind (splitFrame (k 6) (k 0) (k 8)) fun _ =>
        bind (splitFrame (k 7) (k 1) (k 8)) fun _ =>
          bind (stackEdgeKey (edgeKeyStacks k)) fun _ =>
            bind (frame (k 2) (k 9)) fun _ => pure true
    else pure false

/-- **Emit all keys in the same order as the decoded pair list.**

Source: derived here. -/
noncomputable def stackEdgeKeyList (k : Fin 10 ↪ K) : Program K Unit :=
  bind (iterate (edgeKeyListStep k)) fun _ => move (k 9) (k 2)

private theorem encoded_edgeKey_length (u v : ℕ) :
    (bitEncode (undirectedEdgeKey (u, v))).length ≤
      2 * ((encodeNat u).length + (encodeNat v).length) + 1 := by
  rw [BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat]
  by_cases h : u ≤ v
  · have hkey : undirectedEdgeKey (u, v) = (u, v) := by
      unfold undirectedEdgeKey
      rw [ite_eq_left h]
    rw [hkey]
    exact BinaryNatEncoding.bitEncode_pair_nat_length_le _
  · have hkey : undirectedEdgeKey (u, v) = (v, u) := by
      unfold undirectedEdgeKey
      rw [ite_eq_right h]
      rfl
    rw [hkey, Nat.add_comm u.size v.size]
    exact BinaryNatEncoding.bitEncode_pair_nat_length_le _

private theorem edgeKeyListStep_cons (k : Fin 10 ↪ K) (S : Store K) (u v : ℕ)
    (ls rs : List Bool) (hl : S (k 6) = delimit (encodeNat u) ++ ls)
    (hr : S (k 7) = delimit (encodeNat v) ++ rs)
    (he : ∀ i : Fin 10, i ≠ 6 → i ≠ 7 → i ≠ 9 → S (k i) = []) :
    Works (edgeKeyListStep k) (10 * ((S (k 6)).length + (S (k 7)).length) + 20) S
      (some (true, update (setTwo S (k 6) (k 7) ls rs) (k 9)
        ((delimit (bitEncode (undirectedEdgeKey (u, v)))).reverse ++ S (k 9)))) := by
  let a := k 6
  let b := k 7
  let p := k 0
  let q := k 1
  let key := k 2
  let tmp := k 8
  let out := k 9
  let word := bitEncode (undirectedEdgeKey (u, v))
  let U := setTwo S a p ls (encodeNat u)
  let V := setTwo U b q rs (encodeNat v)
  let W := update (setTwo V p q [] []) key word
  let T := update (setTwo S a b ls rs) out ((delimit word).reverse ++ S out)
  let P := splitFrame a p tmp
  let Q := splitFrame b q tmp
  let R := stackEdgeKey (edgeKeyStacks k)
  let F := frame key out
  let cont (more : Bool) := if more then
    bind P fun _ => bind Q fun _ => bind R fun _ => bind F fun _ => pure true
    else pure false
  have hne : S a ≠ [] := by rw [hl]; cases encodeNat u <;> simp [delimit]
  have hpeek : Works (hasWord a) 1 S (some (true, S)) := by
    have h := hasWord_run a S
    cases hw : S a <;> simp_all
  have hU {i : Fin 10} (ha : i ≠ 6) (hp : i ≠ 0) : U (k i) = S (k i) := by
    simp only [U, setTwo, a, p, update_of_ne (k.injective.ne ha), update_of_ne (k.injective.ne hp)]
  have hV {i : Fin 10} (hb : i ≠ 7) (hq : i ≠ 1) : V (k i) = U (k i) := by
    simp only [V, setTwo, b, q, update_of_ne (k.injective.ne hb), update_of_ne (k.injective.ne hq)]
  have hU₇ : U b = S b := hU (by decide) (by decide)
  have ht : S tmp = [] := he _ (by decide) (by decide) (by decide)
  have hU₈ : U tmp = [] := (hU (by decide) (by decide)).trans ht
  have hU₁ : U q = [] :=
    (hU (by decide) (by decide)).trans (he _ (by decide) (by decide) (by decide))
  have hP : Works P ((S a).length + 2) S (some ((), U)) := by
    have h := splitFrame_run a p tmp (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S ht
    have he₀ : S p = [] := he _ (by decide) (by decide) (by decide)
    rw [show undelimit (S a) = some (encodeNat u, ls) from by rw [hl, undelimit_delimit]] at h
    simpa only [Option.map_some, he₀, List.append_nil] using h
  have hQ : Works Q ((S b).length + 2) U (some ((), V)) := by
    have h := splitFrame_run b q tmp (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) U hU₈
    have he₁ : undelimit (S b) = some (encodeNat v, rs) := by rw [hr, undelimit_delimit]
    rw [hU₇, he₁] at h
    simpa only [Option.map_some, hU₁, List.append_nil] using h
  have hva : V p = encodeNat u := (hV (by decide) (by decide)).trans (update_self _ _ _)
  have hvb : V q = encodeNat v := update_self _ _ _
  have hkeep {i : Fin 10} (ha : i ≠ 6) (hb : i ≠ 7) (hp : i ≠ 0) (hq : i ≠ 1) :
      V (k i) = S (k i) := (hV hb hq).trans (hU ha hp)
  have hv0 (i : Fin 10) (ha : i ≠ 6) (hb : i ≠ 7) (ho : i ≠ 9) (hp : i ≠ 0) (hq : i ≠ 1) :
      V (k i) = [] := (hkeep ha hb hp hq).trans (he i ha hb ho)
  have hvkey : V key = [] := hv0 _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hR := stackEdgeKey_run (edgeKeyStacks k) V u v hva hvb
    (hv0 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hv0 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hv0 5 (by decide) (by decide) (by decide) (by decide) (by decide))
  change Works R (6 * ((V p).length + (V q).length) + 10) V
    (some ((), update (setTwo V p q [] []) key (word ++ V key))) at hR
  rw [hva, hvb, hvkey, List.append_nil] at hR
  have hwk : W key = word := update_self _ _ _
  have hwo : W out = S out := by
    have h₀ : out ≠ key := k.injective.ne (by decide)
    have h₁ : out ≠ p := k.injective.ne (by decide)
    have h₂ : out ≠ q := k.injective.ne (by decide)
    have hout : V out = S out := hkeep (i := 9) (by decide) (by decide) (by decide) (by decide)
    simp only [W, setTwo, update_of_ne h₀, update_of_ne h₁, update_of_ne h₂, hout]
  have hstate : setTwo W key out [] ((delimit word).reverse ++ S out) = T := by
    have hpa : p ≠ a := k.injective.ne (by decide)
    have hpb : p ≠ b := k.injective.ne (by decide)
    have hqa : q ≠ a := k.injective.ne (by decide)
    have hqb : q ≠ b := k.injective.ne (by decide)
    have hab : a ≠ b := k.injective.ne (by decide)
    funext i
    by_cases ho : i = out
    · subst i
      simp only [T, setTwo, update_self]
    by_cases hk : i = key
    · subst i
      have hka : key ≠ a := k.injective.ne (by decide)
      have hkb : key ≠ b := k.injective.ne (by decide)
      have hnil : S key = [] := he _ (by decide) (by decide) (by decide)
      simp [T, setTwo, ho, hka, hkb, hnil]
    by_cases hp : i = p
    · subst i
      have hpq : p ≠ q := k.injective.ne (by decide)
      have hnil : S p = [] := he _ (by decide) (by decide) (by decide)
      simp [T, W, setTwo, ho, hk, hpa, hpb, hpq, hnil]
    by_cases hq : i = q
    · subst i
      have hnil : S q = [] := he _ (by decide) (by decide) (by decide)
      simp [T, W, setTwo, ho, hk, hqa, hqb, hnil]
    by_cases ha : i = a
    · subst i
      simp [T, W, V, U, setTwo, ho, hk, hp, hq, hab]
    by_cases hb : i = b
    · subst i
      simp [T, W, V, setTwo, ho, hk, hp, hq]
    simp [T, W, V, U, setTwo, ho, hk, hp, hq, ha, hb]
  have hF := frame_run key out (k.injective.ne (by decide)) W
  rw [hwk, hwo, hstate] at hF
  have h := bind_some (q := cont) hpeek
    (bind_some (q := fun _ : Unit => bind Q fun _ => bind R fun _ => bind F fun _ => pure true) hP
      (bind_some (q := fun _ : Unit => bind R fun _ => bind F fun _ => pure true) hQ
        (bind_some (q := fun _ : Unit => bind F fun _ => pure true) hR
          (bind_some (q := fun _ : Unit => pure true) hF (pure_run true T)))))
  have hlen₀ : (encodeNat u).length ≤ (S a).length := by
    rw [hl, List.length_append, length_delimit]
    omega
  have hlen₁ : (encodeNat v).length ≤ (S b).length := by
    rw [hr, List.length_append, length_delimit]
    omega
  have hlen₂ : word.length ≤ 2 * ((encodeNat u).length + (encodeNat v).length) + 1 :=
    encoded_edgeKey_length u v
  change Works (bind (hasWord a) cont) (10 * ((S a).length + (S b).length) + 20) S _
  exact h.mono (by omega)


/-- **The emitted key list uses at most twice the sum of the canonical column lengths.**

Source: derived here. -/
theorem edgeKeyList_length_le (edges : List (ℕ × ℕ)) :
    (bitEncode (edges.map undirectedEdgeKey)).length ≤
      2 * ((bitEncode (edges.map Prod.fst)).length + (bitEncode (edges.map Prod.snd)).length) := by
  induction edges with
  | nil => decide
  | cons uv edges ih =>
    obtain ⟨u, v⟩ := uv
    change (delimit (bitEncode (undirectedEdgeKey (u, v))) ++
        bitEncode (edges.map undirectedEdgeKey)).length ≤
      2 * ((delimit (encodeNat u) ++ bitEncode (edges.map Prod.fst)).length +
        (delimit (encodeNat v) ++ bitEncode (edges.map Prod.snd)).length)
    have hk := encoded_edgeKey_length u v
    simp only [List.length_append, length_delimit]
    omega

private theorem edgeKeyList_iterate_run_aux (k : Fin 10 ↪ K) (S : Store K)
    (edges : List (ℕ × ℕ)) (L R : ℕ)
    (hl : S (k 6) = bitEncode (edges.map Prod.fst))
    (hr : S (k 7) = bitEncode (edges.map Prod.snd))
    (he : ∀ i : Fin 10, i ≠ 6 → i ≠ 7 → i ≠ 9 → S (k i) = [])
    (hL : (S (k 6)).length ≤ L) (hR : (S (k 7)).length ≤ R) :
    Works (iterate (edgeKeyListStep k)) ((edges.length + 1) * (10 * (L + R) + 20)) S
      (some ((), update (setTwo S (k 6) (k 7) [] []) (k 9)
        ((bitEncode (edges.map undirectedEdgeKey)).reverse ++ S (k 9)))) := by
  let C := 10 * (L + R) + 20
  induction edges generalizing S with
  | nil =>
    have hl' : S (k 6) = [] := hl
    have hr' : S (k 7) = [] := hr
    have hpeek : Works (hasWord (k 6)) 1 S (some (false, S)) := by
      simpa [hl'] using hasWord_run (k 6) S
    let cont (more : Bool) := if more then
      bind (splitFrame (k 6) (k 0) (k 8)) fun _ =>
        bind (splitFrame (k 7) (k 1) (k 8)) fun _ =>
          bind (stackEdgeKey (edgeKeyStacks k)) fun _ =>
            bind (frame (k 2) (k 9)) fun _ => pure true
      else pure false
    have h : Works (edgeKeyListStep k) 2 S (some (false, S)) :=
      bind_some (q := cont) hpeek (pure_run false S)
    have hs : setTwo S (k 6) (k 7) [] [] = S := by
      have h₁ : update S (k 6) [] = S := by rw [← hl', update_eq_self]
      have h₂ : update S (k 7) [] = S := by rw [← hr', update_eq_self]
      rw [setTwo, h₁, h₂]
    have hc : 2 ≤ C := by dsimp [C]; omega
    have hbase : (bitEncode (([] : List (ℕ × ℕ)).map undirectedEdgeKey)).reverse ++ S (k 9) =
        S (k 9) := rfl
    simpa only [List.length_nil, Nat.zero_add, Nat.one_mul, hs, hbase, update_eq_self] using
      (repeat_stop h).mono hc
  | cons uv edges ih =>
    obtain ⟨u, v⟩ := uv
    let l := bitEncode (edges.map Prod.fst)
    let r := bitEncode (edges.map Prod.snd)
    let word := delimit (bitEncode (undirectedEdgeKey (u, v)))
    let T := update (setTwo S (k 6) (k 7) l r) (k 9) (word.reverse ++ S (k 9))
    have hl' : S (k 6) = delimit (encodeNat u) ++ l := hl
    have hr' : S (k 7) = delimit (encodeNat v) ++ r := hr
    have hcost : 10 * ((S (k 6)).length + (S (k 7)).length) + 20 ≤ C := by
      dsimp only [C]
      omega
    have hstep : Works (edgeKeyListStep k) C S (some (true, T)) :=
      (edgeKeyListStep_cons k S u v l r hl' hr' he).mono hcost
    have hT {i : Fin 10} (h6 : i ≠ 6) (h7 : i ≠ 7) (h9 : i ≠ 9) : T (k i) = S (k i) := by
      simp only [T, setTwo, update_of_ne (k.injective.ne h6), update_of_ne (k.injective.ne h7),
        update_of_ne (k.injective.ne h9)]
    have hlT : T (k 6) = l := by
      simp only [T, setTwo, update_of_ne (k.injective.ne (by decide : (6 : Fin 10) ≠ 7)),
        update_of_ne (k.injective.ne (by decide : (6 : Fin 10) ≠ 9)), update_self]
    have hrT : T (k 7) = r := by
      simp only [T, setTwo, update_of_ne (k.injective.ne (by decide : (7 : Fin 10) ≠ 9)),
        update_self]
    have hoT : T (k 9) = word.reverse ++ S (k 9) := by simp only [T, update_self]
    have hLT : (T (k 6)).length ≤ L := by
      have hle : (delimit (encodeNat u) ++ l).length ≤ L := hl' ▸ hL
      rw [hlT]
      rw [List.length_append] at hle
      omega
    have hRT : (T (k 7)).length ≤ R := by
      have hle : (delimit (encodeNat v) ++ r).length ≤ R := hr' ▸ hR
      rw [hrT]
      rw [List.length_append] at hle
      omega
    have hrec := ih T hlT hrT (fun i h6 h7 h9 => (hT h6 h7 h9).trans (he i h6 h7 h9)) hLT hRT
    rw [hoT] at hrec
    have hword : (bitEncode (((u, v) :: edges).map undirectedEdgeKey)).reverse ++ S (k 9) =
        (bitEncode (edges.map undirectedEdgeKey)).reverse ++ (word.reverse ++ S (k 9)) := by
      change (word ++ bitEncode (edges.map undirectedEdgeKey)).reverse ++ S (k 9) = _
      rw [List.reverse_append, List.append_assoc]
    have hstate : update (setTwo T (k 6) (k 7) [] []) (k 9)
        ((bitEncode (edges.map undirectedEdgeKey)).reverse ++ (word.reverse ++ S (k 9))) =
        update (setTwo S (k 6) (k 7) [] []) (k 9)
          ((bitEncode (((u, v) :: edges).map undirectedEdgeKey)).reverse ++ S (k 9)) := by
      rw [hword]
      have hab : k 6 ≠ k 7 := k.injective.ne (by decide)
      funext j
      by_cases h9 : j = k 9
      · subst j
        simp only [update_self]
      by_cases h6 : j = k 6
      · subst j
        simp only [setTwo, update_of_ne h9, update_of_ne hab, update_self]
      by_cases h7 : j = k 7
      · subst j
        simp only [setTwo, update_of_ne h9, update_self]
      simp only [T, setTwo, update_of_ne h9, update_of_ne h6, update_of_ne h7]
    rw [hstate] at hrec
    have h := repeat_more hstep hrec
    have hlen : ((u, v) :: edges).length + 1 = 1 + (edges.length + 1) := by
      simp only [List.length_cons]
      omega
    have htime : C + (edges.length + 1) * C = (((u, v) :: edges).length + 1) * C := by
      rw [hlen]
      simpa only [Nat.one_mul] using (Nat.add_mul 1 (edges.length + 1) C).symm
    exact h.mono (by change C + (edges.length + 1) * C ≤ _; rw [htime])

/-- **Write the whole canonical key list with an actual polynomial-time bound.** The two
canonical columns from the pair-list parser are consumed. Scratch is empty on return.

Source: derived here. -/
theorem stackEdgeKeyList_run (k : Fin 10 ↪ K) (S : Store K) (edges : List (ℕ × ℕ))
    (hl : S (k 6) = bitEncode (edges.map Prod.fst))
    (hr : S (k 7) = bitEncode (edges.map Prod.snd))
    (he : ∀ i : Fin 10, i ≠ 6 → i ≠ 7 → S (k i) = []) :
    let B := (S (k 6)).length + (S (k 7)).length
    Works (stackEdgeKeyList k) ((edges.length + 1) * (10 * B + 20) + (2 * B + 1)) S
      (some ((), update (setTwo S (k 6) (k 7) [] []) (k 2)
        (bitEncode (edges.map undirectedEdgeKey)))) := by
  let a := k 6
  let b := k 7
  let acc := k 9
  let dst := k 2
  let B := (S a).length + (S b).length
  let word := bitEncode (edges.map undirectedEdgeKey)
  let T := update (setTwo S a b [] []) acc word.reverse
  have hacc : S acc = [] := he _ (by decide) (by decide)
  have hiter : Works (iterate (edgeKeyListStep k))
      ((edges.length + 1) * (10 * B + 20)) S (some ((), T)) := by
    have h := edgeKeyList_iterate_run_aux k S edges _ _ hl hr (fun i h6 h7 _ => he i h6 h7)
      le_rfl le_rfl
    simpa only [show S (k 9) = [] from hacc, List.append_nil] using h
  have hTa : T acc = word.reverse := update_self _ _ _
  have hTd : T dst = [] := by
    have hda : dst ≠ a := k.injective.ne (by decide)
    have hdb : dst ≠ b := k.injective.ne (by decide)
    have hdt : dst ≠ acc := k.injective.ne (by decide)
    simp only [T, setTwo, update_of_ne hda, update_of_ne hdb, update_of_ne hdt,
      show S dst = [] from he _ (by decide) (by decide)]
  have hstate : setTwo T acc dst [] word = update (setTwo S a b [] []) dst word := by
    have hat : acc ≠ a := k.injective.ne (by decide)
    have hbt : acc ≠ b := k.injective.ne (by decide)
    funext j
    by_cases hd : j = dst
    · subst j
      simp only [setTwo, update_self]
    by_cases ht : j = acc
    · subst j
      simp only [setTwo, update_of_ne hd, update_self, update_of_ne hat, update_of_ne hbt, hacc]
    simp only [T, setTwo, update_of_ne hd, update_of_ne ht]
  have hmove := move_run acc dst (k.injective.ne (by decide)) T
  rw [hTa, hTd, List.length_reverse, List.reverse_reverse, List.append_nil, hstate] at hmove
  have hw : word.length ≤ 2 * B := by
    have h := edgeKeyList_length_le edges
    rw [← hl, ← hr] at h
    exact h
  exact (bind_some (q := fun _ : Unit => move acc dst) hiter hmove).mono
    (Nat.add_le_add_left (Nat.add_le_add_right hw 1) _)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
