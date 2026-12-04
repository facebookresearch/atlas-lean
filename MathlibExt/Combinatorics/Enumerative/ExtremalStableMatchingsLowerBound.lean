/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ExtremalStableMatchings

/-!
# An exponential lower bound for the extremal stable matching count

Split the agents $0, \dots, n - 1$ on each side into the blocks $\{2b, 2b + 1\}$ for
$b < \lfloor n/2 \rfloor$, plus the leftover agent $n - 1$ when $n$ is odd. In the crossed
profile every man ranks the woman with his own index first and her block partner second, and
every woman ranks the block partner of her index first and the man with her own index second;
the leftover man and woman rank each other first. Every matching that, block by block, either
keeps or crosses the pairs is stable, so some complete strict profile has at least
$2^{\lfloor n/2 \rfloor}$ stable matchings.

The bound is not sharp: the cyclic $3 \times 3$ profile (a Latin square) has three stable
matchings, more than $2^{\lfloor 3/2 \rfloor} = 2$.

This is the simple construction behind $f(n) \ge 2^{\lfloor n/2 \rfloor}$, not the
Irving–Leather power-of-two instances, Thurber's extension, or any asymptotic estimate.

## References

* Ken-ichi Kawarabayashi, Hikaru Wada and Masataka Yoneda, *A Sub-$3^n$ Upper Bound on the
  Number of Stable Matchings*, arXiv:2611.06604v1 (2026), §1.2 and Figure 2.
* Ebrahim Ghorbani and Matthias Mnich, *A $2.81^n$ upper bound on the number of stable
  matchings*, arXiv:2611.06494v1 (2026), abstract (the extremal count $\mathrm{SM}(n)$).
-/

@[expose] public section

namespace MetaMathlibExt.StableMatchingSequences

variable {n : ℕ}

/-- Every profile's stable matching count is at most the maximum over all profiles. -/
theorem stableMatchingCount_le_maxStableMatchingCount (P : PreferenceProfile n) :
    stableMatchingCount P ≤ maxStableMatchingCount n :=
  Finset.le_sup (Finset.mem_univ P)

/-- **Block partner.** Agent $2b$ and agent $2b + 1$ are partners whenever $2b + 1 < n$; when $n$
is odd, the leftover agent $n - 1$ is its own partner. -/
def blockPartner (x : Fin n) : Fin n :=
  if h : x.val % 2 = 0 ∧ x.val + 1 < n then ⟨x.val + 1, h.2⟩
  else if x.val % 2 = 1 then ⟨x.val - 1, by omega⟩ else x

theorem blockPartner_val (x : Fin n) :
    (blockPartner x : ℕ) =
      if x.val % 2 = 0 ∧ x.val + 1 < n then x.val + 1
      else if x.val % 2 = 1 then x.val - 1 else x.val := by
  unfold blockPartner
  split_ifs <;> rfl

/-- The block partner of the block partner is the agent itself. -/
theorem blockPartner_blockPartner (x : Fin n) : blockPartner (blockPartner x) = x := by
  apply Fin.ext
  have := x.isLt
  rw [blockPartner_val, blockPartner_val]
  split_ifs at * <;> omega

/-- Block partners lie in the same block. -/
theorem blockPartner_val_div_two (x : Fin n) : (blockPartner x : ℕ) / 2 = x.val / 2 := by
  rw [blockPartner_val]
  split_ifs <;> omega

/-- **Ranking with prescribed top two.** For agents $a$ and $b$ of `Fin n`, a ranking (position to
agent) that puts $a$ at position $0$ and, when $b \ne a$, $b$ at position $1$. -/
def topTwo (a b : Fin n) : Equiv.Perm (Fin n) :=
  if h : b = a then Equiv.swap ⟨0, a.pos⟩ a
  else
    have : 1 < n := by
      have := a.isLt; have := b.isLt; have := Fin.val_ne_of_ne h; omega
    (Equiv.swap ⟨1, this⟩ (Equiv.swap ⟨0, a.pos⟩ a b)).trans (Equiv.swap ⟨0, a.pos⟩ a)

theorem topTwo_symm_left (a b : Fin n) : ((topTwo a b).symm a : ℕ) = 0 := by
  suffices h : (topTwo a b).symm a = ⟨0, a.pos⟩ from congrArg Fin.val h
  rw [Equiv.symm_apply_eq]
  unfold topTwo
  split_ifs with h
  · exact (Equiv.swap_apply_left _ _).symm
  · have : 1 < n := by
      have := a.isLt; have := b.isLt; have := Fin.val_ne_of_ne h; omega
    have h0 : Equiv.swap ⟨1, this⟩ (Equiv.swap ⟨0, a.pos⟩ a b) ⟨0, a.pos⟩ = ⟨0, a.pos⟩ := by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact fun h' => absurd (congrArg Fin.val h') (by simp)
      · intro h'
        exact h ((Equiv.swap_apply_eq_iff.mp h'.symm).trans (Equiv.swap_apply_left _ _))
    rw [Equiv.trans_apply, h0, Equiv.swap_apply_left]

theorem topTwo_symm_right {a b : Fin n} (hb : b ≠ a) : ((topTwo a b).symm b : ℕ) = 1 := by
  have h1 : 1 < n := by
    have := a.isLt; have := b.isLt; have := Fin.val_ne_of_ne hb; omega
  suffices h : (topTwo a b).symm b = ⟨1, h1⟩ from congrArg Fin.val h
  rw [Equiv.symm_apply_eq]
  unfold topTwo
  simp only [hb, ↓reduceDIte]
  rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

/-- **Crossed-block profile.** Man $i$ ranks woman $i$ first and her block partner second; woman
$j$ ranks the block partner of man $j$ first and man $j$ second. Inside each block
$\{2b, 2b + 1\}$ this is the crossed $2 \times 2$ market, and a leftover agent $n - 1$ (for odd
$n$) is the mutual first choice of the leftover agent on the other side. -/
def crossedBlockProfile (n : ℕ) : PreferenceProfile n :=
  (fun i => topTwo i (blockPartner i), fun j => topTwo (blockPartner j) j)

theorem manRank_crossedBlockProfile_self (i : Fin n) : manRank (crossedBlockProfile n) i i = 0 :=
  topTwo_symm_left _ _

theorem manRank_crossedBlockProfile_blockPartner {i : Fin n} (h : blockPartner i ≠ i) :
    manRank (crossedBlockProfile n) i (blockPartner i) = 1 :=
  topTwo_symm_right h

theorem eq_of_manRank_crossedBlockProfile_eq_zero {i j : Fin n}
    (h : manRank (crossedBlockProfile n) i j = 0) : j = i := by
  have h' := (manRank_crossedBlockProfile_self i).symm ▸ h
  exact (Equiv.injective _ (Fin.ext h' : _))

theorem womanRank_crossedBlockProfile_blockPartner (j : Fin n) :
    womanRank (crossedBlockProfile n) j (blockPartner j) = 0 :=
  topTwo_symm_left _ _

theorem womanRank_crossedBlockProfile_self {j : Fin n} (h : blockPartner j ≠ j) :
    womanRank (crossedBlockProfile n) j j = 1 :=
  topTwo_symm_right (Ne.symm h)

/-- **Block-wise crossing.** For a choice $s$ of blocks, the matching that crosses the pairs of
every chosen block $\{2b, 2b + 1\}$ (man $2b$ marries woman $2b + 1$ and man $2b + 1$ marries
woman $2b$) and keeps every other agent with the partner of the same index. -/
def blockSwap (s : Fin (n / 2) → Bool) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm
    (fun x => if h : x.val / 2 < n / 2 then (if s ⟨x.val / 2, h⟩ then blockPartner x else x)
      else x)
    (by
      intro x
      by_cases h : x.val / 2 < n / 2
      · by_cases hs : s ⟨x.val / 2, h⟩
        · have h' : (blockPartner x : ℕ) / 2 < n / 2 := (blockPartner_val_div_two x).symm ▸ h
          have hs' : s ⟨(blockPartner x : ℕ) / 2, h'⟩ := by
            simpa only [blockPartner_val_div_two] using hs
          simp only [h, hs, h', hs', ↓reduceDIte, ↓reduceIte, blockPartner_blockPartner]
        · simp only [h, hs, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      · simp only [h, ↓reduceDIte])

theorem blockSwap_symm (s : Fin (n / 2) → Bool) : (blockSwap s).symm = blockSwap s :=
  Function.Involutive.toPerm_symm _

theorem blockSwap_apply_eq_or (s : Fin (n / 2) → Bool) (x : Fin n) :
    blockSwap s x = x ∨ blockSwap s x = blockPartner x := by
  simp only [blockSwap, Function.Involutive.coe_toPerm]
  split_ifs <;> simp

theorem blockSwap_apply_even (s : Fin (n / 2) → Bool) (b : Fin (n / 2)) :
    (blockSwap s ⟨2 * b.val, by omega⟩ : ℕ) = if s b then 2 * b.val + 1 else 2 * b.val := by
  have hb := b.isLt
  let x : Fin n := ⟨2 * b.val, by omega⟩
  have hxv : (x : ℕ) = 2 * b.val := rfl
  have hlt : (x : ℕ) / 2 < n / 2 := by omega
  have hs : s ⟨(x : ℕ) / 2, hlt⟩ = s b := congrArg s (Fin.ext (by simp only [hxv]; omega))
  change (if h : (x : ℕ) / 2 < n / 2 then (if s ⟨(x : ℕ) / 2, h⟩ then blockPartner x else x)
    else x : Fin n).val = _
  simp only [hlt, ↓reduceDIte, hs]
  split_ifs
  · rw [blockPartner_val, hxv]
    split_ifs <;> omega
  · rfl

/-- Different choices of crossed blocks give different matchings. -/
theorem blockSwap_injective : Function.Injective (blockSwap (n := n)) := by
  intro s t hst
  funext b
  have h := blockSwap_apply_even s b
  rw [hst, blockSwap_apply_even t b] at h
  cases hs : s b <;> cases ht : t b <;> simp_all

/-- **Every block-wise crossing is stable.** In the crossed-block profile, each matching that keeps
or crosses each block is stable: a man who is not with his first choice is with his second
choice, his first choice is then with her own first choice, and every other woman is ranked
below his partner. -/
theorem isStableMatching_crossedBlockProfile_blockSwap (s : Fin (n / 2) → Bool) :
    IsStableMatching (crossedBlockProfile n) (blockSwap s) := by
  rw [isStableMatching_iff]
  rintro i j ⟨hm, hw⟩
  have self : blockSwap s i ≠ i := by
    intro h
    rw [h, manRank_crossedBlockProfile_self] at hm
    exact Nat.not_lt_zero _ hm
  have hp : blockSwap s i = blockPartner i := (blockSwap_apply_eq_or s i).resolve_left self
  rw [hp, manRank_crossedBlockProfile_blockPartner (hp ▸ self)] at hm
  obtain rfl := eq_of_manRank_crossedBlockProfile_eq_zero (Nat.lt_one_iff.mp hm)
  rw [blockSwap_symm, hp, womanRank_crossedBlockProfile_blockPartner] at hw
  exact Nat.not_lt_zero _ hw

/-- **The crossed-block profile has at least $2^{\lfloor n/2 \rfloor}$ stable matchings.** -/
theorem two_pow_half_le_stableMatchingCount_crossedBlockProfile (n : ℕ) :
    2 ^ (n / 2) ≤ stableMatchingCount (crossedBlockProfile n) := by
  let f : (Fin (n / 2) → Bool) →
      {μ : Equiv.Perm (Fin n) // IsStableMatching (crossedBlockProfile n) μ} :=
    fun s => ⟨blockSwap s, isStableMatching_crossedBlockProfile_blockSwap s⟩
  have hf : Function.Injective f := fun s t h => blockSwap_injective (congrArg Subtype.val h)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, stableMatchingCount]
    using Nat.card_le_card_of_injective f hf

/-- **Exponential lower bound for the extremal stable matching count.** For every $n$, some
complete strict preference profile of $n$ men and $n$ women has at least
$2^{\lfloor n/2 \rfloor}$ stable matchings.

Source: Kawarabayashi, Wada and Yoneda, arXiv:2611.06604v1 (2026), §1.2 and Figure 2. -/
theorem two_pow_half_le_maxStableMatchingCount (n : ℕ) :
    2 ^ (n / 2) ≤ maxStableMatchingCount n :=
  (two_pow_half_le_stableMatchingCount_crossedBlockProfile n).trans
    (stableMatchingCount_le_maxStableMatchingCount _)

/-- **Cyclic $3 \times 3$ profile.** Man $i$ ranks woman $i + r$ at position $r$, and woman $j$
ranks man $j + 1 + r$ at position $r$ (indices modulo $3$). -/
def cyclicProfileThree : PreferenceProfile 3 :=
  (fun i => Equiv.addLeft i, fun j => Equiv.addLeft (j + 1))

/-- Each cyclic shift $i \mapsto i + c$ is stable for the cyclic $3 \times 3$ profile: every man
gets his position-$c$ choice and every woman her position-$(2 - c)$ choice. -/
theorem isStableMatching_cyclicProfileThree (c : Fin 3) :
    IsStableMatching cyclicProfileThree (Equiv.addRight c) := by
  rw [isStableMatching_iff]
  revert c
  decide +kernel

theorem three_le_stableMatchingCount_cyclicProfileThree :
    3 ≤ stableMatchingCount cyclicProfileThree := by
  let f : Fin 3 → {μ : Equiv.Perm (Fin 3) // IsStableMatching cyclicProfileThree μ} :=
    fun c => ⟨Equiv.addRight c, isStableMatching_cyclicProfileThree c⟩
  have hf : Function.Injective f := by
    intro c d h
    simpa [f] using congrArg (fun μ : {μ : Equiv.Perm (Fin 3) // _} => μ.1 0) h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, stableMatchingCount]
    using Nat.card_le_card_of_injective f hf

/-- **The block bound is not sharp for three agents per side.** Some complete strict profile of
three men and three women has more than $2^{\lfloor 3/2 \rfloor} = 2$ stable matchings. -/
theorem two_pow_half_lt_maxStableMatchingCount_three :
    2 ^ (3 / 2) < maxStableMatchingCount 3 :=
  Nat.lt_of_lt_of_le (by decide : 2 ^ (3 / 2) < 3)
    (three_le_stableMatchingCount_cyclicProfileThree.trans
      (stableMatchingCount_le_maxStableMatchingCount _))

end MetaMathlibExt.StableMatchingSequences
