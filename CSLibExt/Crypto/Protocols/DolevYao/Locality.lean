/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Crypto.Protocols.DolevYao.Saturation

/-!
# Locality and completeness for Dolev-Yao intruder deduction

The second half of Cortier and Kremer, "Formal Models and Techniques for Analyzing Security
Protocols", Section 3.3, Theorem 3.1 and its proof, for the deduction relation `Deducible` of
Figure 3.1 and the saturation procedure `isDeducible`. For a finite knowledge set `S` and a goal
`t`, let `U = st(S ∪ {t})` be the subterms of `S` and of `t`.

`DeducibleWithin U S t` is deduction of `t` from `S` by a proof tree all of whose labels lie in
`U`. The main results are completeness of the saturation (every goal deducible from `S` is
reached); Proposition 3.2, locality of the Dolev-Yao system in the sense of Definition 3.6 (a goal
deducible from `S` has a proof tree labelled in `st(S ∪ {t})`); soundness and completeness of the
procedure together; and the
resulting `Decidable` instance for deduction from a finite knowledge set.

Model boundaries: finite knowledge sets; the inference system of Figure 3.1 without a public-key
composition rule, as in `Deducible`. Locality is stated in the existential form of Definition 3.6;
the stronger property shown in the proof of Proposition 3.2 (every minimal proof tree is
labelled in `st(S ∪ {t})`) needs
proof trees with a size and is not stated here. Running time on a machine model is not stated.
-/

set_option autoImplicit false

@[expose] public section

universe u

namespace Cslib.Crypto.Protocols.DolevYao

/-- Deduction from `S` by proof trees all of whose labels lie in `U`: the rules of `Deducible`,
each with its conclusion required to lie in `U`. The premises are again derivations within `U`, so
every label of the tree, the conclusion included, lies in `U`. -/
inductive DeducibleWithin {A : Type u} (U S : Set (Msg A)) : Msg A → Prop where
  | mem {m : Msg A} : m ∈ S → m ∈ U → DeducibleWithin U S m
  | pair {m n : Msg A} : DeducibleWithin U S m → DeducibleWithin U S n → Msg.pair m n ∈ U →
      DeducibleWithin U S (Msg.pair m n)
  | fst {m n : Msg A} : DeducibleWithin U S (Msg.pair m n) → m ∈ U → DeducibleWithin U S m
  | snd {m n : Msg A} : DeducibleWithin U S (Msg.pair m n) → n ∈ U → DeducibleWithin U S n
  | senc {m k : Msg A} : DeducibleWithin U S m → DeducibleWithin U S k → Msg.senc m k ∈ U →
      DeducibleWithin U S (Msg.senc m k)
  | sdec {m k : Msg A} : DeducibleWithin U S (Msg.senc m k) → DeducibleWithin U S k → m ∈ U →
      DeducibleWithin U S m
  | aenc {m k : Msg A} : DeducibleWithin U S m → DeducibleWithin U S k → Msg.aenc m k ∈ U →
      DeducibleWithin U S (Msg.aenc m k)
  | adec {m k : Msg A} : DeducibleWithin U S (Msg.aenc m (Msg.pk k)) → DeducibleWithin U S k →
      m ∈ U → DeducibleWithin U S m

/-- A derivation within `U` is a derivation. -/
theorem DeducibleWithin.deducible {A : Type u} {U S : Set (Msg A)} {t : Msg A}
    (h : DeducibleWithin U S t) : Deducible S t := by
  induction h with
  | mem hS _ => exact Deducible.mem hS
  | pair _ _ _ ih1 ih2 => exact Deducible.pair ih1 ih2
  | fst _ _ ih => exact Deducible.fst ih
  | snd _ _ ih => exact Deducible.snd ih
  | senc _ _ _ ih1 ih2 => exact Deducible.senc ih1 ih2
  | sdec _ _ _ ih1 ih2 => exact Deducible.sdec ih1 ih2
  | aenc _ _ _ ih1 ih2 => exact Deducible.aenc ih1 ih2
  | adec _ _ _ ih1 ih2 => exact Deducible.adec ih1 ih2

/-- The conclusion of a derivation within `U` lies in `U`. -/
theorem DeducibleWithin.conclusion_mem {A : Type u} {U S : Set (Msg A)} {t : Msg A}
    (h : DeducibleWithin U S t) : t ∈ U := by
  induction h <;> assumption

/-- Every member of `S` lies in `st(S ∪ {t})`. -/
theorem subset_subtermSet_insert {A : Type u} [DecidableEq A] (S : Finset (Msg A))
    (t : Msg A) : S ⊆ subtermSet (insert t S) := by
  intro s hs
  simp only [subtermSet, Finset.mem_biUnion]
  exact ⟨s, Finset.mem_insert_of_mem hs, Msg.mem_subterms_self s⟩

/-- The goal `t` lies in `st(S ∪ {t})`. -/
theorem mem_subtermSet_insert_self {A : Type u} [DecidableEq A] (S : Finset (Msg A))
    (t : Msg A) : t ∈ subtermSet (insert t S) := by
  simp only [subtermSet, Finset.mem_biUnion]
  exact ⟨t, Finset.mem_insert_self t S, Msg.mem_subterms_self t⟩

/-- `subtermSet T` is closed under subterms. -/
theorem mem_subtermSet_of_mem_subterms {A : Type u} [DecidableEq A] {T : Finset (Msg A)}
    {w : Msg A} (hw : w ∈ subtermSet T) {v : Msg A} (hv : v ∈ w.subterms) :
    v ∈ subtermSet T := by
  simp only [subtermSet, Finset.mem_biUnion] at hw ⊢
  obtain ⟨s, hs, hws⟩ := hw
  exact ⟨s, hs, Msg.subterms_trans hv hws⟩

/-- With no bound on the labels, deduction within the bound is deduction. -/
theorem deducibleWithin_univ_iff {A : Type u} (S : Set (Msg A)) (t : Msg A) :
    DeducibleWithin Set.univ S t ↔ Deducible S t := by
  constructor
  · exact DeducibleWithin.deducible
  · intro h
    induction h with
    | mem hm => exact DeducibleWithin.mem hm (Set.mem_univ _)
    | pair _ _ ih1 ih2 => exact DeducibleWithin.pair ih1 ih2 (Set.mem_univ _)
    | fst _ ih => exact DeducibleWithin.fst ih (Set.mem_univ _)
    | snd _ ih => exact DeducibleWithin.snd ih (Set.mem_univ _)
    | senc _ _ ih1 ih2 => exact DeducibleWithin.senc ih1 ih2 (Set.mem_univ _)
    | sdec _ _ ih1 ih2 => exact DeducibleWithin.sdec ih1 ih2 (Set.mem_univ _)
    | aenc _ _ ih1 ih2 => exact DeducibleWithin.aenc ih1 ih2 (Set.mem_univ _)
    | adec _ _ ih1 ih2 => exact DeducibleWithin.adec ih1 ih2 (Set.mem_univ _)

/-- **Local soundness of the saturation.** Every message that the saturation of `S` for `t`
contains has a derivation from `S` all of whose labels lie in `st(S ∪ {t})`. -/
theorem deducibleWithin_of_mem_saturation {A : Type u} [DecidableEq A] {S : Finset (Msg A)}
    {t u : Msg A} (h : u ∈ saturation S t) :
    DeducibleWithin (↑(subtermSet (insert t S)) : Set (Msg A)) (↑S : Set (Msg A)) u := by
  have hSB : ∀ s : Msg A, s ∈ S →
      s ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) := by
    intro s hs
    exact Finset.mem_coe.mpr (subset_subtermSet_insert S t hs)
  have hgen : ∀ (n : ℕ) (v : Msg A),
      v ∈ (saturationRound (subtermSet (insert t S)))^[n] S →
      DeducibleWithin (↑(subtermSet (insert t S)) : Set (Msg A))
        (↑S : Set (Msg A)) v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      exact DeducibleWithin.mem (Finset.mem_coe.mpr hv) (hSB v hv)
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply'] at hv
      simp only [saturationRound, Finset.mem_union, Finset.mem_filter] at hv
      rcases hv with hv | ⟨hvU, hstep⟩
      · exact ih v hv
      · have hvB : v ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) :=
          Finset.mem_coe.mpr hvU
        rw [oneStep_iff] at hstep
        rcases hstep with ⟨m, n, rfl, hm, hn⟩ | ⟨n, h⟩ | ⟨m, h⟩ |
          ⟨m, k, rfl, hm, hk⟩ | ⟨k, h, hk⟩ | ⟨m, k, rfl, hm, hk⟩ |
          ⟨k, h, hk⟩
        · exact DeducibleWithin.pair (ih m hm) (ih n hn) hvB
        · exact DeducibleWithin.fst (ih _ h) hvB
        · exact DeducibleWithin.snd (ih _ h) hvB
        · exact DeducibleWithin.senc (ih m hm) (ih k hk) hvB
        · exact DeducibleWithin.sdec (ih _ h) (ih k hk) hvB
        · exact DeducibleWithin.aenc (ih m hm) (ih k hk) hvB
        · exact DeducibleWithin.adec (ih _ h) (ih k hk) hvB
  exact hgen _ u h

/-- **Completeness of the saturation.** Every goal deducible from a finite knowledge set `S` lies
in the saturation of `S` for that goal. -/
theorem mem_saturation_of_deducible {A : Type u} [DecidableEq A] {S : Finset (Msg A)}
    {t : Msg A} (h : Deducible (↑S : Set (Msg A)) t) : t ∈ saturation S t := by
  have hBclosed : ∀ (w v : Msg A),
      w ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) → v ∈ w.subterms →
      v ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) := by
    intro w v hw hv
    exact Finset.mem_coe.mpr
      (mem_subtermSet_of_mem_subterms (Finset.mem_coe.mp hw) hv)
  have htB : t ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) :=
    Finset.mem_coe.mpr (mem_subtermSet_insert_self S t)
  have hSB : ∀ s : Msg A, s ∈ S →
      s ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) := by
    intro s hs
    exact Finset.mem_coe.mpr (subset_subtermSet_insert S t hs)
  have hstep : ∀ (u : Msg A),
      u ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) →
      OneStep (saturation S t) u → u ∈ saturation S t := by
    intro u huB h1
    have hfix := saturationRound_saturation S t
    have huU : u ∈ subtermSet (insert t S) := Finset.mem_coe.mp huB
    have hmem : u ∈ saturationRound (subtermSet (insert t S))
        (saturation S t) := by
      simp only [saturationRound, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨huU, h1⟩
    rw [hfix] at hmem
    exact hmem
  have key : ∀ {w : Msg A}
      (d : Deducible (↑S : Set (Msg A)) w),
      (w ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) → w ∈ saturation S t) ∧
      (∀ a b : Msg A, Msg.pair a b ∈ w.subterms →
        Msg.pair a b ∉ (↑(subtermSet (insert t S)) : Set (Msg A)) →
        a ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) → a ∈ saturation S t) ∧
      (∀ a b : Msg A, Msg.pair a b ∈ w.subterms →
        Msg.pair a b ∉ (↑(subtermSet (insert t S)) : Set (Msg A)) →
        b ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) → b ∈ saturation S t) ∧
      (∀ a k : Msg A, Msg.senc a k ∈ w.subterms →
        Msg.senc a k ∉ (↑(subtermSet (insert t S)) : Set (Msg A)) →
        a ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) → a ∈ saturation S t) ∧
      (∀ a k : Msg A, Msg.aenc a (Msg.pk k) ∈ w.subterms →
        Msg.aenc a (Msg.pk k) ∉ (↑(subtermSet (insert t S)) : Set (Msg A)) →
        a ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) → a ∈ saturation S t) := by
    intro w d
    induction d
    case mem =>
      rename_i m hS
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _
        exact subset_saturation S t (Finset.mem_coe.mp hS)
      · intro a b hst hnot _
        exact absurd (hBclosed m _ (hSB m (Finset.mem_coe.mp hS)) hst) hnot
      · intro a b hst hnot _
        exact absurd (hBclosed m _ (hSB m (Finset.mem_coe.mp hS)) hst) hnot
      · intro a k hst hnot _
        exact absurd (hBclosed m _ (hSB m (Finset.mem_coe.mp hS)) hst) hnot
      · intro a k hst hnot _
        exact absurd (hBclosed m _ (hSB m (Finset.mem_coe.mp hS)) hst) hnot
    case pair =>
      rename_i m n _d1 _d2 ih1 ih2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hpairB
        have hmB : m ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) :=
          hBclosed _ _ hpairB (by simp [Msg.subterms, Msg.mem_subterms_self])
        have hnB : n ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) :=
          hBclosed _ _ hpairB (by simp [Msg.subterms, Msg.mem_subterms_self])
        have hmS : m ∈ saturation S t := ih1.1 hmB
        have hnS : n ∈ saturation S t := ih2.1 hnB
        refine hstep _ hpairB ?_
        rw [oneStep_iff]
        exact Or.inl ⟨m, n, rfl, hmS, hnS⟩
      · intro a b h hnot haB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · simp only [Msg.pair.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ih1.1 haB
        · exact ih1.2.1 a b h hnot haB
        · exact ih2.2.1 a b h hnot haB
      · intro a b h hnot hbB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · simp only [Msg.pair.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ih2.1 hbB
        · exact ih1.2.2.1 a b h hnot hbB
        · exact ih2.2.2.1 a b h hnot hbB
      · intro a k h hnot haB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · cases h
        · exact ih1.2.2.2.1 a k h hnot haB
        · exact ih2.2.2.2.1 a k h hnot haB
      · intro a k h hnot haB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · cases h
        · exact ih1.2.2.2.2 a k h hnot haB
        · exact ih2.2.2.2.2 a k h hnot haB
    case fst =>
      rename_i m n _d ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hmB
        by_cases hpairB : Msg.pair m n ∈
          (↑(subtermSet (insert t S)) : Set (Msg A))
        · have hpairS : Msg.pair m n ∈ saturation S t := ih.1 hpairB
          refine hstep _ hmB ?_
          rw [oneStep_iff]
          exact Or.inr (Or.inl ⟨n, hpairS⟩)
        · exact ih.2.1 m n (Msg.mem_subterms_self _) hpairB hmB
      · intro a b h hnot haB
        have h2 : Msg.pair a b ∈ (Msg.pair m n).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih.2.1 a b h2 hnot haB
      · intro a b h hnot hbB
        have h2 : Msg.pair a b ∈ (Msg.pair m n).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih.2.2.1 a b h2 hnot hbB
      · intro a k h hnot haB
        have h2 : Msg.senc a k ∈ (Msg.pair m n).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih.2.2.2.1 a k h2 hnot haB
      · intro a k h hnot haB
        have h2 : Msg.aenc a (Msg.pk k) ∈ (Msg.pair m n).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih.2.2.2.2 a k h2 hnot haB
    case snd =>
      rename_i m n _d ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hnB
        by_cases hpairB : Msg.pair m n ∈
          (↑(subtermSet (insert t S)) : Set (Msg A))
        · have hpairS : Msg.pair m n ∈ saturation S t := ih.1 hpairB
          refine hstep _ hnB ?_
          rw [oneStep_iff]
          exact Or.inr (Or.inr (Or.inl ⟨m, hpairS⟩))
        · exact ih.2.2.1 m n (Msg.mem_subterms_self _) hpairB hnB
      · intro a b h hnot haB
        have h2 : Msg.pair a b ∈ (Msg.pair m n).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih.2.1 a b h2 hnot haB
      · intro a b h hnot hbB
        have h2 : Msg.pair a b ∈ (Msg.pair m n).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih.2.2.1 a b h2 hnot hbB
      · intro a k h hnot haB
        have h2 : Msg.senc a k ∈ (Msg.pair m n).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih.2.2.2.1 a k h2 hnot haB
      · intro a k h hnot haB
        have h2 : Msg.aenc a (Msg.pk k) ∈ (Msg.pair m n).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih.2.2.2.2 a k h2 hnot haB
    case senc =>
      rename_i m k _d1 _d2 ih1 ih2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hsencB
        have hmB : m ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) :=
          hBclosed _ _ hsencB (by simp [Msg.subterms, Msg.mem_subterms_self])
        have hkB : k ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) :=
          hBclosed _ _ hsencB (by simp [Msg.subterms, Msg.mem_subterms_self])
        have hmS : m ∈ saturation S t := ih1.1 hmB
        have hkS : k ∈ saturation S t := ih2.1 hkB
        refine hstep _ hsencB ?_
        rw [oneStep_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, k, rfl, hmS, hkS⟩)))
      · intro a b h hnot haB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · cases h
        · exact ih1.2.1 a b h hnot haB
        · exact ih2.2.1 a b h hnot haB
      · intro a b h hnot hbB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · cases h
        · exact ih1.2.2.1 a b h hnot hbB
        · exact ih2.2.2.1 a b h hnot hbB
      · intro a k' h hnot haB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · simp only [Msg.senc.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ih1.1 haB
        · exact ih1.2.2.2.1 a k' h hnot haB
        · exact ih2.2.2.2.1 a k' h hnot haB
      · intro a k' h hnot haB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · cases h
        · exact ih1.2.2.2.2 a k' h hnot haB
        · exact ih2.2.2.2.2 a k' h hnot haB
    case sdec =>
      rename_i m k _d1 _d2 ih1 ih2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hmB
        by_cases hsencB : Msg.senc m k ∈
          (↑(subtermSet (insert t S)) : Set (Msg A))
        · have hsencS : Msg.senc m k ∈ saturation S t := ih1.1 hsencB
          have hkB : k ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) :=
            hBclosed _ _ hsencB
              (by simp [Msg.subterms, Msg.mem_subterms_self])
          have hkS : k ∈ saturation S t := ih2.1 hkB
          refine hstep _ hmB ?_
          rw [oneStep_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hsencS, hkS⟩))))
        · exact ih1.2.2.2.1 m k (Msg.mem_subterms_self _) hsencB hmB
      · intro a b h hnot haB
        have h2 : Msg.pair a b ∈ (Msg.senc m k).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih1.2.1 a b h2 hnot haB
      · intro a b h hnot hbB
        have h2 : Msg.pair a b ∈ (Msg.senc m k).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih1.2.2.1 a b h2 hnot hbB
      · intro a k' h hnot haB
        have h2 : Msg.senc a k' ∈ (Msg.senc m k).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih1.2.2.2.1 a k' h2 hnot haB
      · intro a k' h hnot haB
        have h2 : Msg.aenc a (Msg.pk k') ∈ (Msg.senc m k).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih1.2.2.2.2 a k' h2 hnot haB
    case aenc =>
      rename_i m k _d1 _d2 ih1 ih2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro haencB
        have hmB : m ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) :=
          hBclosed _ _ haencB (by simp [Msg.subterms, Msg.mem_subterms_self])
        have hkB : k ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) :=
          hBclosed _ _ haencB (by simp [Msg.subterms, Msg.mem_subterms_self])
        have hmS : m ∈ saturation S t := ih1.1 hmB
        have hkS : k ∈ saturation S t := ih2.1 hkB
        refine hstep _ haencB ?_
        rw [oneStep_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨m, k, rfl, hmS, hkS⟩)))))
      · intro a b h hnot haB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · cases h
        · exact ih1.2.1 a b h hnot haB
        · exact ih2.2.1 a b h hnot haB
      · intro a b h hnot hbB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · cases h
        · exact ih1.2.2.1 a b h hnot hbB
        · exact ih2.2.2.1 a b h hnot hbB
      · intro a k' h hnot haB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · cases h
        · exact ih1.2.2.2.1 a k' h hnot haB
        · exact ih2.2.2.2.1 a k' h hnot haB
      · intro a k' h hnot haB
        simp only [Msg.subterms, Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (h | h) | h
        · simp only [Msg.aenc.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact ih1.1 haB
        · exact ih1.2.2.2.2 a k' h hnot haB
        · exact ih2.2.2.2.2 a k' h hnot haB
    case adec =>
      rename_i m k _d1 _d2 ih1 ih2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hmB
        by_cases haencB : Msg.aenc m (Msg.pk k) ∈
          (↑(subtermSet (insert t S)) : Set (Msg A))
        · have haencS : Msg.aenc m (Msg.pk k) ∈ saturation S t :=
            ih1.1 haencB
          have hkB : k ∈ (↑(subtermSet (insert t S)) : Set (Msg A)) :=
            hBclosed _ _ haencB
              (by simp [Msg.subterms, Msg.mem_subterms_self])
          have hkS : k ∈ saturation S t := ih2.1 hkB
          refine hstep _ hmB ?_
          rw [oneStep_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨k, haencS, hkS⟩)))))
        · exact ih1.2.2.2.2 m k (Msg.mem_subterms_self _) haencB hmB
      · intro a b h hnot haB
        have h2 : Msg.pair a b ∈ (Msg.aenc m (Msg.pk k)).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih1.2.1 a b h2 hnot haB
      · intro a b h hnot hbB
        have h2 : Msg.pair a b ∈ (Msg.aenc m (Msg.pk k)).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih1.2.2.1 a b h2 hnot hbB
      · intro a k' h hnot haB
        have h2 : Msg.senc a k' ∈ (Msg.aenc m (Msg.pk k)).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih1.2.2.2.1 a k' h2 hnot haB
      · intro a k' h hnot haB
        have h2 : Msg.aenc a (Msg.pk k') ∈ (Msg.aenc m (Msg.pk k)).subterms :=
          Msg.subterms_trans h (by simp [Msg.subterms, Msg.mem_subterms_self])
        exact ih1.2.2.2.2 a k' h2 hnot haB
  exact (key h).1 htB

/-- **Locality** (Cortier and Kremer, Proposition 3.2, with locality as in Definition 3.6,
for this Dolev-Yao system). A goal `t`
is deducible from a finite knowledge set `S` exactly when it has a derivation from `S` all of whose
labels lie in `st(S ∪ {t})`. -/
theorem deducible_iff_deducibleWithin {A : Type u} [DecidableEq A] (S : Finset (Msg A))
    (t : Msg A) :
    Deducible (↑S : Set (Msg A)) t ↔
      DeducibleWithin (↑(subtermSet (insert t S)) : Set (Msg A)) (↑S : Set (Msg A)) t := by
  constructor
  · intro h
    exact deducibleWithin_of_mem_saturation (mem_saturation_of_deducible h)
  · intro h
    exact h.deducible

/-- **Completeness of the procedure.** The procedure accepts every goal deducible from `S`. -/
theorem isDeducible_of_deducible {A : Type u} [DecidableEq A] {S : Finset (Msg A)} {t : Msg A}
    (h : Deducible (↑S : Set (Msg A)) t) : isDeducible S t = true := by
  have hm := mem_saturation_of_deducible h
  simp [isDeducible, hm]

/-- **Soundness and completeness of the procedure.** The procedure accepts `t` exactly when `t`
is deducible from `S`. -/
theorem isDeducible_iff {A : Type u} [DecidableEq A] (S : Finset (Msg A)) (t : Msg A) :
    isDeducible S t = true ↔ Deducible (↑S : Set (Msg A)) t := by
  exact ⟨deducible_of_isDeducible, isDeducible_of_deducible⟩

/-- Deduction from a finite knowledge set is decidable, by the saturation procedure. -/
instance Deducible.instDecidable {A : Type u} [DecidableEq A] (S : Finset (Msg A)) (t : Msg A) :
    Decidable (Deducible (↑S : Set (Msg A)) t) :=
  decidable_of_iff _ (isDeducible_iff S t)

end Cslib.Crypto.Protocols.DolevYao

end
