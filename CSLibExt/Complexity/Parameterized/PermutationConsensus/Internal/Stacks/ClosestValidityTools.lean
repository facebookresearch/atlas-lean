/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit

@[expose] public section

/-! # Exact layouts for homogeneous Boolean-stack component calls -/

namespace Cslib.Complexity.ClosestValidityTools

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding PolynomialEncoding

set_option autoImplicit false

variable {K L : Type} [DecidableEq K] {M : L → TM2.Stmt (fun _ : K => Bool) L Bool}

/- Lifting a known run, with an explicit host layout at its end. -/
theorem embed_to {J A : Type} [DecidableEq J]
    {E : SEmb (fun _ : J => Bool) (fun _ : K => Bool)} {φ : A → L}
    {P : A → TM2.Stmt (fun _ : J => Bool) A Bool} (he : Embeds E φ P M)
    {t : ℕ} {l l' : A} {v v' : Bool} {S T : J → List Bool} {s q : K → List Bool}
    (hr : RunLe P t ⟨some l, v, S⟩ ⟨some l', v', T⟩)
    (hs : Agree E S s) (hq : Agree E T q) (hf : Frame E s q) :
    RunLe M t ⟨some (φ l), v, s⟩ ⟨some (φ l'), v', q⟩ := by
  obtain ⟨u, hu, ha, hfu⟩ := runLe_embed φ he hr hs
  have h : u = q := by
    funext k
    by_cases hi : ∃ j, E.e j = k
    · obtain ⟨j, rfl⟩ := hi
      exact (ha j).trans (hq j).symm
    · have hn (j : J) : E.e j ≠ k := fun hj => hi ⟨j, hj⟩
      exact (hfu k hn).trans (hf k hn).symm
  exact h ▸ hu

/- Copy a whole Boolean word, with the result expressed as a single stack update. -/
theorem copy_run {a b t : K} {first second next : L}
    (h₁ : M first = moveB a t some id first second)
    (h₂ : M second = splitB t a b some id id second next)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (S : K → List Bool) (v : Bool) (ht : S t = []) :
    RunLe M (2 * (S a).length + 2) ⟨some first, v, S⟩
      ⟨some next, false, update S b (S a ++ S b)⟩ := by
  obtain ⟨T, hr, ha, hs, hb, hf⟩ := copyB_run h₁ h₂ hab hat hbt
    (ga := id) (fun _ => rfl) (fun _ => rfl) (S a) [] v S
    (by simp) rfl (by rw [ht]; rfl)
  have he : T = update S b (S a ++ S b) := by
    funext k
    by_cases hkb : k = b
    · subst k; simpa using hb
    rw [update_of_ne hkb]
    by_cases hka : k = a
    · subst k; exact ha
    by_cases hkt : k = t
    · subst k; exact hs
    exact hf k hka hkb hkt
  exact (he ▸ hr).le le_rfl

/- Move a whole Boolean word in reverse order above a destination suffix. -/
theorem move_run {a b : K} {self next : L}
    (hp : M self = moveB a b some id self next) (hab : a ≠ b)
    (S : K → List Bool) (v : Bool) :
    ∃ v', RunLe M ((S a).length + 1) ⟨some self, v, S⟩
      ⟨some next, v', update (update S a []) b ((S a).reverse ++ S b)⟩ := by
  obtain ⟨v', T, hr, ha, hb, hf⟩ := moveB_run hp hab (S a) (S a) [] v S
    (by simp) (by simp [IsBitBlock]) rfl
  have he : T = update (update S a []) b ((S a).reverse ++ S b) := by
    funext k
    by_cases hkb : k = b
    · subst k; simpa using hb
    rw [update_of_ne hkb]
    by_cases hka : k = a
    · subst k; simpa using ha
    rw [update_of_ne hka]
    exact hf k hka hkb
  exact ⟨v', (he ▸ hr).le le_rfl⟩

/- Clear a single Boolean stack, preserving every other stack. -/
theorem clear_run {a : K} {self next : L} (hp : M self = cleanS [a] self next)
    (S : K → List Bool) (v : Bool) :
    RunLe M ((S a).length + 1) ⟨some self, v, S⟩ ⟨some next, false, update S a []⟩ := by
  have hr := MetaMathlibExt.TM2Program.clean_run hp (by simp) (S a).length v S
    (by intro k hk; simp only [List.mem_singleton] at hk; subst k; rfl)
  have he : (fun k => if k ∈ [a] then [] else S k) = update S a [] := by
    funext k
    by_cases hk : k = a <;> simp [hk, update_of_ne]
  rwa [he] at hr

/- Distinct Boolean stack keys for a call to the pinned pair splitter. -/
structure SplitKeys (K : Type) where
  /- Frame and remainder input. -/
  src : K
  /- Decoded first payload. -/
  dst : K
  /- Initially empty scratch. -/
  tmp : K
  /- Source and destination differ. -/
  sd : src ≠ dst
  /- Source and scratch differ. -/
  st : src ≠ tmp
  /- Destination and scratch differ. -/
  dt : dst ≠ tmp

/- Map the three splitter keys to the caller's distinct stack keys. -/
def SplitKeys.emb (f : SplitKeys K) : SEmb (fun _ : PairSplit.K => Bool) (fun _ : K => Bool) where
  e
    | .input => f.src
    | .left => f.dst
    | .scratch => f.tmp
  inj a b h := by
    cases a <;> cases b <;>
      simp_all [f.sd, f.st, f.dt, Ne.symm f.sd, Ne.symm f.st, Ne.symm f.dt]
  ι _ := Equiv.refl Bool

/- Extract one complete frame in original order, with both changed stacks given explicitly. -/
theorem split_run (f : SplitKeys K) (φ : PairSplit.Lab → L)
    (he : Embeds f.emb φ PairSplit.prog M) (p r : List Bool) (S : K → List Bool)
    (v : Bool) (hs : S f.src = delimit p ++ r) (ht : S f.tmp = []) :
    ∃ v', RunLe M (2 * p.length + 2) ⟨some (φ .read), v, S⟩
      ⟨some (φ .good), v', update (update S f.src r) f.dst (p ++ S f.dst)⟩ := by
  obtain ⟨v', hr⟩ := PairSplit.run_delimit p r (S f.dst) v
  refine ⟨v', embed_to he (hr.le le_rfl) ?_ ?_ ?_⟩
  · intro k
    cases k <;> simp [SplitKeys.emb, PairSplit.st, hs, ht]
  · intro k
    cases k <;> simp [SplitKeys.emb, PairSplit.st, ht, f.sd, f.st.symm, f.dt.symm]
  · intro k hk
    have ha : k ≠ f.src := (hk .input).symm
    have hb : k ≠ f.dst := (hk .left).symm
    simp [update_of_ne ha, update_of_ne hb]

end Cslib.Complexity.ClosestValidityTools
