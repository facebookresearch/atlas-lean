/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Stutter equivalence for LTL over ω-words
-/
module

public import CSLibExt.Logics.LTL.OmegaWord

/-!
# Stutter equivalence for LTL over ω-words

Two ω-words are *stutter equivalent* when they agree up to finite repetition of
letters: both words split into infinitely many positive finite blocks carrying
the same infinite sequence of atom labels. This file provides the syntactic
class of `next`-free formulas, the stutter-equivalence relation, the cut
arithmetic used to locate blocks, and the invariance of `next`-free formulas
under stutter equivalence.

## Main definitions

* `Cslib.LTL.Word.NextFree φ`: the formula `φ` contains no `next` operator.
* `Cslib.LTL.Word.StutterEquiv valuation u v`: `u` and `v` are stutter equivalent.
* `Cslib.LTL.Word.blockOf c hc0 hmono i`: the block of position `i` for cuts `c`.

## Main statements

* `stutter_exists_block`: every position lies in some block.
* `block_unique`: the block of a position is unique.
* `stutterEquiv_refl` and `stutterEquiv_symm`: reflexivity and symmetry.
* `stutter_equiv_ltlx`: stutter-equivalent words agree on `next`-free formulas.

## References

* C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008,
  Section 7.7 (stuttering equivalence).
-/

@[expose] public section

namespace Cslib
namespace LTL
namespace Word

/-! ### Next-free formulas -/

/-- **Next-free LTL formulas.** An LTL formula is *next-free* when it is built from atoms and
truth using only negation, conjunction and until; in particular it contains no `next` operator.
Since `eventually`, `always` and `release` unfold to `until`, `not` and `top`, formulas built
with them qualify automatically when their parts do. -/
inductive NextFree {Atom : Type*} : Formula Atom → Prop where
  | atom (a : Atom) : NextFree (.atom a)
  | top : NextFree .top
  | not {φ : Formula Atom} : NextFree φ → NextFree (.not φ)
  | and {φ ψ : Formula Atom} : NextFree φ → NextFree ψ → NextFree (.and φ ψ)
  | until {φ ψ : Formula Atom} : NextFree φ → NextFree ψ → NextFree (.until φ ψ)

/-- **Eventually preserves next-freedom.** For every LTL formula $\varphi$, the formula
$\mathbf{F}\,\varphi$ is next-free if and only if $\varphi$ is. -/
theorem nextFree_eventually {Atom : Type*} {φ : Formula Atom} :
    NextFree (Formula.eventually φ) ↔ NextFree φ := by
  simp only [Formula.eventually]
  constructor
  · intro h
    cases h
    next _ hφ => exact hφ
  · intro h
    exact .until .top h

/-- **Always preserves next-freedom.** For every LTL formula $\varphi$, the formula
$\mathbf{G}\,\varphi$ is next-free if and only if $\varphi$ is. -/
theorem nextFree_always {Atom : Type*} {φ : Formula Atom} :
    NextFree (Formula.always φ) ↔ NextFree φ := by
  rw [Formula.always]
  constructor
  · intro h
    cases h
    next h =>
      have h' := nextFree_eventually.mp h
      cases h'
      next h'' => exact h''
  · intro h
    exact .not (nextFree_eventually.mpr (.not h))

/-- **Release preserves next-freedom.** For all LTL formulas $\varphi$ and $\psi$, the formula
$\varphi \mathbin{\mathbf{R}} \psi$ is next-free if and only if both parts are. -/
theorem nextFree_release {Atom : Type*} {φ ψ : Formula Atom} :
    NextFree (Formula.release φ ψ) ↔ NextFree φ ∧ NextFree ψ := by
  rw [Formula.release]
  constructor
  · intro h
    cases h
    next h =>
      cases h
      next hφ hψ =>
        cases hφ
        next hφ =>
          cases hψ
          next hψ => exact ⟨hφ, hψ⟩
  · rintro ⟨hφ, hψ⟩
    exact .not (.until (.not hφ) (.not hψ))

/-! ### Cut arithmetic -/

/-- **Every position lies in a block.** If $c : \mathbb{N} \to \mathbb{N}$ is strictly monotone
with $c(0) = 0$, then every position $i$ lies in some block $[c(k), c(k+1))$. -/
theorem stutter_exists_block (c : ℕ → ℕ) (hc0 : c 0 = 0) (hmono : StrictMono c)
    (i : ℕ) : ∃ k, c k ≤ i ∧ i < c (k + 1) := by
  induction i with
  | zero =>
      refine ⟨0, by simp [hc0], ?_⟩
      have h : c 0 < c (0 + 1) := hmono (by omega)
      rwa [hc0] at h
  | succ i ih =>
      obtain ⟨k, hk, hki⟩ := ih
      by_cases h : i + 1 < c (k + 1)
      · exact ⟨k, by omega, h⟩
      · refine ⟨k + 1, by omega, ?_⟩
        have h2 : c (k + 1) < c (k + 1 + 1) := hmono (by omega)
        omega

/-- **The block of a position is unique.** If position $i$ lies in block $k$ and in block $l$ of
strictly monotone cuts $c$, then $k = l$. -/
theorem block_unique {c : ℕ → ℕ} (hmono : StrictMono c) {k l i : ℕ}
    (hk : c k ≤ i) (hki : i < c (k + 1)) (hl : c l ≤ i) (hli : i < c (l + 1)) :
    k = l := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : c (k + 1) ≤ c l := hmono.monotone h
    omega
  · have hle : c (l + 1) ≤ c k := hmono.monotone h
    omega

/-- **The block of a position.** For strictly monotone cuts $c$ with $c(0) = 0$, the block of
position $i$ is the chosen $k$ with $c(k) \le i < c(k+1)$. -/
noncomputable def blockOf (c : ℕ → ℕ) (hc0 : c 0 = 0) (hmono : StrictMono c)
    (i : ℕ) : ℕ :=
  Classical.choose (stutter_exists_block c hc0 hmono i)

/-- **Specification of `blockOf`.** The chosen block of $i$ indeed contains $i$. -/
theorem blockOf_spec (c : ℕ → ℕ) (hc0 : c 0 = 0) (hmono : StrictMono c) (i : ℕ) :
    c (blockOf c hc0 hmono i) ≤ i ∧ i < c (blockOf c hc0 hmono i + 1) :=
  Classical.choose_spec (stutter_exists_block c hc0 hmono i)

/-- **The block of a position in its block.** If position $i$ lies in block $k$ of strictly
monotone cuts $c$ with `c 0 = 0`, then `blockOf` returns $k$. -/
theorem blockOf_eq_of_mem (c : ℕ → ℕ) (hc0 : c 0 = 0) (hmono : StrictMono c)
    {k i : ℕ} (hk : c k ≤ i) (hki : i < c (k + 1)) :
    blockOf c hc0 hmono i = k := by
  have hspec := blockOf_spec c hc0 hmono i
  exact block_unique hmono hspec.1 hspec.2 hk hki

/-! ### Stutter equivalence -/

/-- **Stutter equivalence of ω-words.** Two ω-words $u$ and $v$ are *stutter equivalent* under a
valuation when there is an infinite sequence $A$ of atom labels and cuts $cu$, $cv$ such that
every block $[cu(k), cu(k+1))$ of $u$ and every block $[cv(k), cv(k+1))$ of $v$ carries the label
$A(k)$. The cuts are strictly increasing from $0$, so every block is positive and finite;
adjacent blocks may carry the same label, and constant words are included. -/
def StutterEquiv {Symbol Atom : Type*} (valuation : Symbol → Atom → Prop)
    (u v : ωSequence Symbol) : Prop :=
  ∃ (A : ℕ → Atom → Prop) (cu cv : ℕ → ℕ),
    cu 0 = 0 ∧ cv 0 = 0 ∧ StrictMono cu ∧ StrictMono cv ∧
      (∀ k i, cu k ≤ i → i < cu (k + 1) → ∀ a, valuation (u i) a ↔ A k a) ∧
      (∀ k j, cv k ≤ j → j < cv (k + 1) → ∀ a, valuation (v j) a ↔ A k a)

/-- **Stutter equivalence is reflexive.** Every ω-word is stutter equivalent to itself, with
singleton blocks. -/
theorem stutterEquiv_refl {Symbol Atom : Type*} (valuation : Symbol → Atom → Prop)
    (u : ωSequence Symbol) : StutterEquiv valuation u u := by
  refine ⟨fun k a => valuation (u k) a, id, id, rfl, rfl,
    strictMono_id, strictMono_id, ?_, ?_⟩
  · intro k i hk hki a
    simp only [id] at hk hki
    have hik : i = k := by omega
    subst hik
    rfl
  · intro k j hk hkj a
    simp only [id] at hk hkj
    have hjk : j = k := by omega
    subst hjk
    rfl

/-- **Stutter equivalence is symmetric.** Swapping the two words swaps their cuts. -/
theorem stutterEquiv_symm {Symbol Atom : Type*} {valuation : Symbol → Atom → Prop}
    {u v : ωSequence Symbol} (h : StutterEquiv valuation u v) :
    StutterEquiv valuation v u := by
  obtain ⟨A, cu, cv, hcu0, hcv0, hcu, hcv, hu, hv⟩ := h
  exact ⟨A, cv, cu, hcv0, hcu0, hcv, hcu, hv, hu⟩

/-! ### Stutter equivalence of suffixes -/

/-- **Shifted cuts for a suffix.** If position $i$ lies in block $k$ of cuts $c$, the shifted
cuts start a fresh block $0$ at $0$ and continue with $c$ shifted down by $i$. -/
def shiftCut (c : ℕ → ℕ) (k i : ℕ) : ℕ → ℕ :=
  fun m => match m with
    | 0 => 0
    | m + 1 => c (k + m + 1) - i

/-- **Shifted cuts are strictly monotone.** For strictly monotone `c` with `i < c (k + 1)`,
the shifted cuts are strictly monotone. -/
theorem strictMono_shiftCut (c : ℕ → ℕ) {k i : ℕ} (hmono : StrictMono c)
    (hi2 : i < c (k + 1)) : StrictMono (shiftCut c k i) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
      change (0 : ℕ) < c (k + 1) - i
      omega
  | succ n =>
      change c (k + n + 1) - i < c (k + n + 1 + 1) - i
      have hlt : c (k + n + 1) < c (k + n + 1 + 1) := hmono (by omega)
      have hle : i ≤ c (k + n + 1) :=
        le_trans (le_of_lt hi2) (hmono.monotone (by omega))
      omega

/-- **Blocks of shifted cuts.** Let $c$ be strictly monotone and let position $i$ lie in block
$k$ of $c$, that is `c k ≤ i` and `i < c (k + 1)`. If $t$ lies in block $m$ of the shifted
cuts `shiftCut c k i`, then $i + t$ lies in block $k + m$ of $c$. -/
theorem shiftCut_mem_of_mem (c : ℕ → ℕ) {k i : ℕ} (hmono : StrictMono c)
    (hi : c k ≤ i) (hi2 : i < c (k + 1)) {m t : ℕ}
    (ht : shiftCut c k i m ≤ t) (ht2 : t < shiftCut c k i (m + 1)) :
    c (k + m) ≤ i + t ∧ i + t < c (k + m + 1) := by
  cases m with
  | zero =>
      have ht2' : t < c (k + 1) - i := ht2
      change c k ≤ i + t ∧ i + t < c (k + 1)
      constructor <;> omega
  | succ m =>
      have ht' : c (k + m + 1) - i ≤ t := ht
      have ht2' : t < c (k + m + 1 + 1) - i := ht2
      have hle : i ≤ c (k + m + 1) :=
        le_trans (le_of_lt hi2) (hmono.monotone (by omega))
      have hle2 : i ≤ c (k + m + 1 + 1) :=
        le_trans (le_of_lt hi2) (hmono.monotone (by omega))
      change c (k + m + 1) ≤ i + t ∧ i + t < c (k + m + 1 + 1)
      constructor <;> omega

/-- **Block labels of a suffix.** If every block $[c(k), c(k+1))$ of $w$ under strictly monotone
cuts $c$ carries the label $A(k)$, and position $i$ lies in block $k$ of $c$, then every block $m$
of the shifted cuts `shiftCut c k i` of the suffix `w.drop i` carries the label $A(k + m)$. -/
private theorem drop_label_shiftCut {Symbol Atom : Type*} {valuation : Symbol → Atom → Prop}
    {w : ωSequence Symbol} {A : ℕ → Atom → Prop} {c : ℕ → ℕ} (hmono : StrictMono c)
    (hw : ∀ k i, c k ≤ i → i < c (k + 1) → ∀ a, valuation (w i) a ↔ A k a)
    {k i : ℕ} (hi : c k ≤ i) (hi2 : i < c (k + 1)) (m t : ℕ)
    (ht : shiftCut c k i m ≤ t) (ht2 : t < shiftCut c k i (m + 1)) (a : Atom) :
    valuation ((w.drop i) t) a ↔ A (k + m) a := by
  obtain ⟨hlo, hhi⟩ := shiftCut_mem_of_mem c hmono hi hi2 ht ht2
  simpa only [ωSequence.get_drop] using hw (k + m) (i + t) hlo hhi a

/-- **Stutter equivalence of aligned suffixes.** Let `cu` and `cv` be strictly monotone, and let
`A` be a sequence of atom labels such that every block of `u` under `cu` and every block of `v`
under `cv` carries the corresponding label `A k` under the valuation. If position `i` of `u`
lies in block `k` of `cu` and position `j` of `v` lies in block `k` of `cv`, then the suffix
of `u` from `i` and the suffix of `v` from `j` are stutter equivalent. -/
theorem stutterEquiv_drop_of_mem_blocks {Symbol Atom : Type*}
    {valuation : Symbol → Atom → Prop} {u v : ωSequence Symbol}
    {A : ℕ → Atom → Prop} {cu cv : ℕ → ℕ}
    (hcu : StrictMono cu) (hcv : StrictMono cv)
    (hu : ∀ k i, cu k ≤ i → i < cu (k + 1) → ∀ a, valuation (u i) a ↔ A k a)
    (hv : ∀ k j, cv k ≤ j → j < cv (k + 1) → ∀ a, valuation (v j) a ↔ A k a)
    {k i j : ℕ} (hi : cu k ≤ i) (hi2 : i < cu (k + 1))
    (hj : cv k ≤ j) (hj2 : j < cv (k + 1)) :
    StutterEquiv valuation (u.drop i) (v.drop j) := by
  exact ⟨fun m => A (k + m), shiftCut cu k i, shiftCut cv k j, rfl, rfl,
    strictMono_shiftCut cu hcu hi2, strictMono_shiftCut cv hcv hj2,
    drop_label_shiftCut hcu hu hi hi2, drop_label_shiftCut hcv hv hj hj2⟩

/-! ### Invariance of next-free LTL -/

/-- **The until case of stutter invariance.** If stutter-equivalent words agree on $\varphi$ and
$\psi$, then satisfaction of $\varphi \mathbin{\mathbf{U}} \psi$ transfers forward along any
stutter equivalence. -/
theorem satisfies_until_of_stutterEquiv {Symbol Atom : Type*}
    {valuation : Symbol → Atom → Prop} {u v : ωSequence Symbol} {φ ψ : Formula Atom}
    (h : StutterEquiv valuation u v)
    (ihφ : ∀ {u' v' : ωSequence Symbol}, StutterEquiv valuation u' v' →
      (Satisfies valuation u' φ ↔ Satisfies valuation v' φ))
    (ihψ : ∀ {u' v' : ωSequence Symbol}, StutterEquiv valuation u' v' →
      (Satisfies valuation u' ψ ↔ Satisfies valuation v' ψ))
    (hsat : Satisfies valuation u (.until φ ψ)) :
    Satisfies valuation v (.until φ ψ) := by
  obtain ⟨A, cu, cv, hcu0, hcv0, hcu, hcv, hu, hv⟩ := h
  rw [Satisfies.until_iff] at hsat ⊢
  simp only [SatisfiesAt] at hsat ⊢
  obtain ⟨m, hψm, hguard⟩ := hsat
  obtain ⟨k, hkm, hmk⟩ := stutter_exists_block cu hcu0 hcu m
  refine ⟨cv k, ?_, ?_⟩
  · have hdrop : StutterEquiv valuation (u.drop m) (v.drop (cv k)) :=
      stutterEquiv_drop_of_mem_blocks hcu hcv hu hv hkm hmk le_rfl
        (hcv (by omega))
    exact (ihψ hdrop).mp hψm
  · intro t ht
    obtain ⟨l, hlt, htl⟩ := stutter_exists_block cv hcv0 hcv t
    have hlk : l < k := by
      by_contra hcon
      have hle : cv k ≤ cv l := hcv.monotone (not_lt.mp hcon)
      omega
    have hsum : cu l < m := by
      have h1 : cu l < cu (l + 1) := hcu (by omega)
      have h2 : cu (l + 1) ≤ cu k := hcu.monotone (by omega)
      omega
    have hdrop : StutterEquiv valuation (u.drop (cu l)) (v.drop t) :=
      stutterEquiv_drop_of_mem_blocks hcu hcv hu hv le_rfl
        (hcu (by omega)) hlt htl
    exact (ihφ hdrop).mp (hguard (cu l) hsum)

/-- **Invariance of `next`-free LTL under stutter equivalence.** Two stutter-equivalent ω-words
satisfy the same `next`-free LTL formulas. -/
theorem stutter_equiv_ltlx {Symbol Atom : Type*}
    {valuation : Symbol → Atom → Prop} {u v : ωSequence Symbol}
    (h : StutterEquiv valuation u v) {φ : Formula Atom} (hφ : NextFree φ) :
    Satisfies valuation u φ ↔ Satisfies valuation v φ := by
  revert h
  revert u v
  induction hφ
  next a =>
    intro u v h
    obtain ⟨A, cu, cv, hcu0, hcv0, hcu, hcv, hu, hv⟩ := h
    have h0u : valuation (u 0) a ↔ A 0 a := hu 0 0 (by omega) (by
      have hlt : cu 0 < cu (0 + 1) := hcu (by omega)
      omega) a
    have h0v : valuation (v 0) a ↔ A 0 a := hv 0 0 (by omega) (by
      have hlt : cv 0 < cv (0 + 1) := hcv (by omega)
      omega) a
    simp only [Satisfies.atom_iff]
    exact h0u.trans h0v.symm
  next =>
    intro _ _ _
    exact Iff.rfl
  next _ ih =>
    intro u v h
    exact not_congr (ih h)
  next _ _ ihφ ihψ =>
    intro u v h
    exact and_congr (ihφ h) (ihψ h)
  next _ _ ihφ ihψ =>
    intro u v h
    exact ⟨satisfies_until_of_stutterEquiv h ihφ ihψ,
      satisfies_until_of_stutterEquiv (stutterEquiv_symm h) ihφ ihψ⟩

/-- **Stutter invariance, forward direction.** If $u$ and $v$ are stutter equivalent and $u$
satisfies a `next`-free formula, so does $v$. -/
theorem satisfies_of_stutterEquiv {Symbol Atom : Type*}
    {valuation : Symbol → Atom → Prop} {u v : ωSequence Symbol}
    (h : StutterEquiv valuation u v) {φ : Formula Atom} (hφ : NextFree φ)
    (hsat : Satisfies valuation u φ) : Satisfies valuation v φ :=
  (stutter_equiv_ltlx h hφ).mp hsat

end Word
end LTL
end Cslib
