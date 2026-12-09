/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.MyhillNerode
public import Mathlib.Computability.NFA
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation
public import MathlibExt.ComputerScience.SuffixTrie

/-!
# Right-language equivalence in a suffix trie

For a finite input string `T`, an ordinary state is essential when its label is a prefix
of `T` or at least two ordinary suffix links point to it (`IsEssential`). The right
language of a state (`rightLanguage`) is the set of continuations accepted from it.
Two ordinary states have the same right language exactly when one occurs on the other's
suffix-link path with no essential state after the starting state on the subpath
(`suffixTrie_rightLanguageEquiv`); each right language is the left quotient of the
suffix language by the state's label, and the right languages are exactly the nonempty
left quotients.

Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14
(1995), 249–260, §5, Theorem 3, https://doi.org/10.1007/BF01206331.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuffixTrie

/-- An ordinary state is essential when its label is a prefix of the input, or when at
least two ordinary suffix links point to it. -/
def IsEssential {α : Type*} (T : List α) (s : State T) : Prop :=
  s.val <+: T ∨ ∃ p q : State T, p ≠ q ∧ SuffixLink T p s ∧ SuffixLink T q s

/-- The right language of an ordinary state: the continuations accepted from it. -/
def rightLanguage {α : Type*} (T : List α) (s : State T) : Language α :=
  (automaton T).acceptsFrom {s}

/-- From any start set, evaluation spells exactly the start labels extended by the input. -/
private theorem mem_evalFrom {α : Type*} (T : List α) (w : List α) (S : Set (State T))
    (s : State T) : s ∈ (automaton T).evalFrom S w ↔ ∃ r ∈ S, s.val = r.val ++ w := by
  induction w generalizing S with
  | nil =>
    simp only [NFA.evalFrom_nil, List.append_nil]
    constructor
    · intro hs
      exact ⟨s, hs, rfl⟩
    · rintro ⟨r, hr, hsr⟩
      have hsr' : s = r := Subtype.ext hsr
      rwa [hsr']
  | cons a w ih =>
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨r, hr, hsr⟩
      rw [NFA.mem_stepSet] at hr
      obtain ⟨t, ht, htr⟩ := hr
      have htr' : r.val = t.val ++ [a] := htr
      refine ⟨t, ht, ?_⟩
      have h1 : s.val = (t.val ++ [a]) ++ w := by rw [hsr, htr']
      have h2 : (t.val ++ [a]) ++ w = t.val ++ (a :: w) := by
        rw [List.append_assoc]
        rfl
      exact h1.trans h2
    · rintro ⟨t, ht, hst⟩
      have hmem : t.val ++ [a] <:+: T := by
        have hpre : t.val ++ [a] <+: s.val := ⟨w, by
          rw [hst, List.append_assoc]
          rfl
        ⟩
        exact hpre.isInfix.trans s.property
      refine ⟨⟨t.val ++ [a], hmem⟩, ?_, ?_⟩
      · exact NFA.mem_stepSet.mpr ⟨t, ht, rfl⟩
      · have h2 : (t.val ++ [a]) ++ w = t.val ++ (a :: w) := by
          rw [List.append_assoc]
          rfl
        exact hst.trans h2.symm

/-- Accepting states are precisely the suffixes of the input. -/
private theorem accept_mem {α : Type*} (T : List α) (s : State T) :
    s ∈ (automaton T).accept ↔ s.val <:+ T :=
  (suffixTrie_specification T).2.2.2.2.2.2.1 s

/-- Accepted words are precisely the suffixes of the input. -/
private theorem accepts_mem {α : Type*} (T : List α) (w : List α) :
    w ∈ (automaton T).accepts ↔ w <:+ T :=
  (suffixTrie_specification T).2.2.2.2.2.2.2.2.2.1 w

/-- A continuation lies in a state's right language exactly when it completes the state's
label to a suffix of the input. -/
private theorem mem_rightLanguage {α : Type*} (T : List α) (u : State T) (w : List α) :
    w ∈ rightLanguage T u ↔ u.val ++ w <:+ T := by
  unfold rightLanguage
  rw [NFA.mem_acceptsFrom]
  constructor
  · rintro ⟨s, hacc, hev⟩
    rw [mem_evalFrom] at hev
    obtain ⟨r, hr, hsr⟩ := hev
    rw [Set.mem_singleton_iff] at hr
    subst hr
    rw [accept_mem] at hacc
    rwa [hsr] at hacc
  · intro h
    have hmem : u.val ++ w <:+: T := h.isInfix
    exact ⟨⟨u.val ++ w, hmem⟩, (accept_mem T _).mpr h,
      (mem_evalFrom T w {u} _).mpr ⟨u, rfl, rfl⟩⟩

/-- Every right language is nonempty: the label occurs in the input, so the rest of the
input follows it. -/
private theorem exists_mem_rightLanguage {α : Type*} (T : List α) (u : State T) :
    ∃ w, w ∈ rightLanguage T u := by
  obtain ⟨pre, post, hT⟩ := u.property
  exact ⟨post, (mem_rightLanguage T u post).mpr ⟨pre, by rw [← List.append_assoc, hT]⟩⟩

/-- Right languages shrink along suffixes: a longer label accepts fewer continuations. -/
private theorem rightLanguage_mono {α : Type*} (T : List α) (s t : State T)
    (h : t.val <:+ s.val) (w : List α) (hw : w ∈ rightLanguage T s) :
    w ∈ rightLanguage T t := by
  rw [mem_rightLanguage] at hw ⊢
  obtain ⟨pre, hpre⟩ := h
  have hsub : t.val ++ w <:+ s.val ++ w := ⟨pre, by rw [← List.append_assoc, hpre]⟩
  exact hsub.trans hw

/-- A suffix link into a non-essential state preserves the right language: every
occurrence of the target label is preceded by the same symbol. -/
private theorem rightLanguage_of_link_of_notEssential {α : Type*} (T : List α)
    (a b : State T) (hlink : SuffixLink T a b) (hess : ¬ IsEssential T b) :
    rightLanguage T a = rightLanguage T b := by
  obtain ⟨c, hc⟩ := hlink
  have hnp : ¬ b.val <+: T := fun h => hess (Or.inl h)
  have huniq : ∀ p q : State T, SuffixLink T p b → SuffixLink T q b → p = q := by
    intro p q hp hq
    by_contra hne
    exact hess (Or.inr ⟨p, q, hne, hp, hq⟩)
  ext w
  rw [mem_rightLanguage, mem_rightLanguage]
  constructor
  · intro h
    have hsub : b.val ++ w <:+ a.val ++ w := by
      rw [hc]
      exact List.suffix_cons _ _
    exact hsub.trans h
  · intro h
    obtain ⟨pre, hpre⟩ := h
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre', c', rfl⟩
    · have hT : b.val ++ w = T := by simpa using hpre
      exact absurd ⟨w, hT⟩ hnp
    · have hT : pre' ++ ((c' :: b.val) ++ w) = T := by
        rw [List.concat_eq_append, List.append_assoc] at hpre
        exact hpre
      have hmem : c' :: b.val <:+: T := ⟨pre', w, by rw [List.append_assoc]; exact hT⟩
      have hplink : SuffixLink T ⟨c' :: b.val, hmem⟩ b := ⟨c', rfl⟩
      have hpa : (⟨c' :: b.val, hmem⟩ : State T) = a := huniq _ _ hplink ⟨c, hc⟩
      have hcc : c' = c := by
        have hval : c' :: b.val = a.val := congrArg Subtype.val hpa
        rw [hc, List.cons.injEq] at hval
        exact hval.1
      rw [hc, ← hcc]
      exact ⟨pre', hT⟩

/-- Distinct sources of a suffix link have disjoint right languages, so a second source
leaves a witness continuation outside the first source's right language. -/
private theorem exists_mem_of_distinct_source {α : Type*} (T : List α) (s m : State T)
    (a : α) (ha : s.val = a :: m.val) (r : State T) (hrs : r ≠ s)
    (hr : SuffixLink T r m) : ∃ w, w ∈ rightLanguage T m ∧ w ∉ rightLanguage T s := by
  obtain ⟨c, hc⟩ := hr
  have hca : c ≠ a := by
    intro hca
    apply hrs
    apply Subtype.ext
    rw [hc, ha, hca]
  obtain ⟨w, hw⟩ := exists_mem_rightLanguage T r
  refine ⟨w, ?_, ?_⟩
  · have hsub : m.val <:+ r.val := ⟨[c], by rw [hc]; rfl⟩
    exact rightLanguage_mono T r m hsub w hw
  · intro hws
    have hs : s.val ++ w <:+ T := (mem_rightLanguage T s w).mp hws
    have hsr : r.val ++ w <:+ T := (mem_rightLanguage T r w).mp hw
    rw [ha] at hs
    rw [hc] at hsr
    have hlen : ((a :: m.val) ++ w).length = ((c :: m.val) ++ w).length := by simp
    have hsuf := List.suffix_of_suffix_length_le hs hsr hlen.le
    have heq := hsuf.eq_of_length hlen
    have hcons : a :: (m.val ++ w) = c :: (m.val ++ w) := heq
    rw [List.cons.injEq] at hcons
    exact hca hcons.1.symm

/-- A suffix link into an essential state is strict: some continuation follows the target
but not the source. -/
private theorem exists_mem_of_essential {α : Type*} (T : List α) (s m : State T)
    (hlink : SuffixLink T s m) (hess : IsEssential T m) :
    ∃ w, w ∈ rightLanguage T m ∧ w ∉ rightLanguage T s := by
  obtain ⟨a, ha⟩ := hlink
  rcases hess with hpre | ⟨p, q, hne, hp, hq⟩
  · obtain ⟨rest, hT⟩ := hpre
    refine ⟨rest, (mem_rightLanguage T m rest).mpr ?_, ?_⟩
    · exact ⟨[], hT⟩
    · rw [mem_rightLanguage]
      intro hcon
      have hle := hcon.length_le
      have hsw : s.val ++ rest = a :: T := by rw [ha, List.cons_append, hT]
      rw [hsw, List.length_cons] at hle
      omega
  · by_cases hps : p = s
    · have hqs : q ≠ s := fun h => hne (hps.trans h.symm)
      exact exists_mem_of_distinct_source T s m a ha q hqs hq
    · exact exists_mem_of_distinct_source T s m a ha p hps hp

/-- Common continuations cancel from suffixes. -/
private theorem suffix_of_suffix_append {α : Type*} (x y w : List α)
    (h : x ++ w <:+ y ++ w) : x <:+ y := by
  obtain ⟨pre, hpre⟩ := h
  have h2 : (pre ++ x) ++ w = y ++ w := by rw [← hpre, List.append_assoc]
  have h3 : pre ++ x = y := (List.append_inj' h2 rfl).1
  exact ⟨pre, h3⟩

/-- Equal right languages with suffix labels are joined by an essential-free suffix-link
path, by induction on the stripped prefix. -/
private theorem rtc_of_eq_of_suffix_aux {α : Type*} (T : List α) (pre : List α) :
    ∀ s t : State T, s.val = pre ++ t.val → rightLanguage T s = rightLanguage T t →
      Relation.ReflTransGen (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b)
        s t := by
  induction pre with
  | nil =>
    intro s t hsuf _hEq
    have hst : s = t := Subtype.ext hsuf
    subst hst
    exact Relation.ReflTransGen.refl
  | cons a pre' ih =>
    intro s t hsuf hEq
    have hmsuf : pre' ++ t.val <:+ s.val := ⟨[a], by rw [hsuf]; rfl⟩
    have hmmem : pre' ++ t.val <:+: T := hmsuf.isInfix.trans s.property
    have hlink : SuffixLink T s ⟨pre' ++ t.val, hmmem⟩ := ⟨a, by rw [hsuf]; rfl⟩
    have hsub1 : ∀ w, w ∈ rightLanguage T s → w ∈ rightLanguage T ⟨pre' ++ t.val, hmmem⟩ :=
      rightLanguage_mono T s _ hmsuf
    have htsuf : t.val <:+ (⟨pre' ++ t.val, hmmem⟩ : State T).val :=
      List.suffix_append pre' t.val
    have hsub2 : ∀ w, w ∈ rightLanguage T ⟨pre' ++ t.val, hmmem⟩ → w ∈ rightLanguage T t :=
      rightLanguage_mono T _ t htsuf
    have hEqm : rightLanguage T ⟨pre' ++ t.val, hmmem⟩ = rightLanguage T t := by
      ext w
      constructor
      · intro hw
        exact hsub2 w hw
      · intro hw
        have hws : w ∈ rightLanguage T s := by rw [hEq]; exact hw
        exact hsub1 w hws
    have hne : ¬ IsEssential T ⟨pre' ++ t.val, hmmem⟩ := by
      intro hess
      obtain ⟨w, hwm, hws⟩ :=
        exists_mem_of_essential T s ⟨pre' ++ t.val, hmmem⟩ hlink hess
      have hEqsm : rightLanguage T s = rightLanguage T ⟨pre' ++ t.val, hmmem⟩ :=
        hEq.trans hEqm.symm
      rw [hEqsm] at hws
      exact hws hwm
    exact Relation.ReflTransGen.head ⟨hlink, hne⟩ (ih _ _ rfl hEqm)

/-- Equal right languages with suffix labels are joined by an essential-free suffix-link
path. -/
private theorem rtc_of_eq_of_suffix {α : Type*} (T : List α) (s t : State T)
    (hEq : rightLanguage T s = rightLanguage T t) (hsuf : t.val <:+ s.val) :
    Relation.ReflTransGen (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b)
      s t := by
  obtain ⟨pre, hpre⟩ := hsuf
  exact rtc_of_eq_of_suffix_aux T pre s t hpre.symm hEq

/-- An essential-free suffix-link path preserves the right language. -/
private theorem eq_of_rtc {α : Type*} (T : List α) (s t : State T)
    (h : Relation.ReflTransGen
      (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b) s t) :
    rightLanguage T s = rightLanguage T t := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (rightLanguage_of_link_of_notEssential T _ _ hbc.1 hbc.2)

/-- **Right-language equivalence in a suffix trie.** Two ordinary states of the suffix trie
of `T` have the same right language (the same set of accepted continuations) exactly when
one occurs on the other's suffix-link path and no state after the starting state on the
subpath between them is essential. A state is equivalent to itself by the length-zero
subpath. Only ordinary states are considered; the auxiliary state plays no role.
Each ordinary state's right language is the left quotient of the suffix language by its label. The
right languages of ordinary states are exactly the nonempty left quotients of the suffix language.

The input is a list, so it is finite; neither a nonempty input nor a finite alphabet is
required. Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14
(1995), 249–260, §5, Theorem 3, https://doi.org/10.1007/BF01206331. -/
public theorem suffixTrie_rightLanguageEquiv {α : Type*} (T : List α) (s t : State T) :
    (rightLanguage T s = rightLanguage T t ↔
      Relation.ReflTransGen (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b) s t ∨
        Relation.ReflTransGen (fun a b : State T => SuffixLink T a b ∧ ¬ IsEssential T b) t s) ∧
    (∀ u : State T, rightLanguage T u = (automaton T).accepts.leftQuotient u.val) ∧
    Set.range (rightLanguage T) =
      {q | q ∈ Set.range (automaton T).accepts.leftQuotient ∧ q ≠ 0}
    := by
  have hquot : ∀ u : State T,
      rightLanguage T u = (automaton T).accepts.leftQuotient u.val := by
    intro u
    ext w
    simp only [mem_rightLanguage, Language.mem_leftQuotient, accepts_mem]
  refine ⟨?_, hquot, ?_⟩
  · constructor
    · intro hEq
      obtain ⟨w₀, hw₀⟩ := exists_mem_rightLanguage T s
      have hs : s.val ++ w₀ <:+ T := (mem_rightLanguage T s w₀).mp hw₀
      have hw₀t : w₀ ∈ rightLanguage T t := hEq ▸ hw₀
      have ht : t.val ++ w₀ <:+ T := (mem_rightLanguage T t w₀).mp hw₀t
      rcases List.suffix_or_suffix_of_suffix hs ht with h | h
      · exact Or.inr (rtc_of_eq_of_suffix T t s hEq.symm (suffix_of_suffix_append _ _ _ h))
      · exact Or.inl (rtc_of_eq_of_suffix T s t hEq (suffix_of_suffix_append _ _ _ h))
    · rintro (h | h)
      · exact eq_of_rtc T s t h
      · exact (eq_of_rtc T t s h).symm
  · ext q
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨⟨u.val, ?_⟩, ?_⟩
      · exact (hquot u).symm
      · intro h0
        obtain ⟨w, hw⟩ := exists_mem_rightLanguage T u
        rw [h0] at hw
        exact Language.notMem_zero w hw
    · rintro ⟨⟨x, hx⟩, hne⟩
      have hex : ∃ w, w ∈ q := by
        by_contra hcon
        have hcon' : ∀ w, w ∉ q := fun w hw => hcon ⟨w, hw⟩
        have hq0 : q = 0 := by
          rw [Language.zero_def]
          exact Set.eq_empty_iff_forall_notMem.mpr hcon'
        exact hne hq0
      obtain ⟨w, hw⟩ := hex
      rw [← hx, Language.mem_leftQuotient, accepts_mem] at hw
      have hxmem : x <:+: T := (List.prefix_append x w).isInfix.trans hw.isInfix
      exact ⟨⟨x, hxmem⟩, (hquot ⟨x, hxmem⟩).trans hx⟩

end Cslib.Algorithms.Lean.SuffixTrie
