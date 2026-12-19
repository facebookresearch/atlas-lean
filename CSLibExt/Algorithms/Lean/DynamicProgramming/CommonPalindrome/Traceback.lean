/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome
public import Mathlib.Data.Finset.Image

/-!
# All optimal alignments versus all optimal spellings

A length-two-or-longer optimum has a unique pair of outer *positions*. Its interior
must itself be optimal for the corresponding open window. After computing the table,
trace only those shells capable of attaining the requested optimum. The optional
enumeration may have exponentially many answers; it is separate from finding one.
-/

public section
namespace Cslib.Algorithms.Lean.CommonPalindrome
open List
variable {α : Type*} [DecidableEq α]

private def traceAt {n m} (ps : List (Pos n m)) (ss : List (Pos n m × Pos n m))
    (score : Pos n m × Pos n m → ℕ) : ℕ → Window n m → List (List (Pos n m))
  | 0,_ => [[]]
  | 1,b => (ps.filter (Inside b ·)).map (fun p => [p])
  | k+2,b => (ss.filter (fun (a,z) => Inside b a ∧ Inside b z ∧ score (a,z) = k)).flatMap
      (fun (a,z) => (traceAt ps ss score k (some (a,z))).map (fun q => a :: (q++[z])))

private theorem trace_sound (x y : List α) (score) (k : ℕ) (b c)
    (m : c ∈ traceAt (matchGrid x y) (shells x (matchGrid x y)) score k b) :
    Good x y b c ∧ c.length = k := by
  let ps := matchGrid x y
  match k with
  | 0 => obtain rfl := List.mem_singleton.mp m; exact ⟨⟨by simp,.nil,.nil⟩,rfl⟩
  | 1 =>
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp m; obtain ⟨mem,inB⟩ := List.mem_filter.mp h
    refine ⟨⟨?_,by simp,.singleton _⟩,rfl⟩; intro i hi; obtain rfl := List.mem_singleton.mp hi
    exact ⟨of_decide_eq_true inB,(mem_matches ..).mp mem⟩
  | k+2 =>
    obtain ⟨⟨a,z⟩,mf,hc⟩ := List.mem_flatMap.mp m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp hc
    obtain ⟨ih,len⟩ := trace_sound x y score k (some (a,z)) q mq
    obtain ⟨ms,h⟩ := List.mem_filter.mp mf; obtain ⟨lo,hi,_⟩ := of_decide_eq_true h
    obtain ⟨ma,mz,az,eq⟩ := (mem_shells ..).mp ms
    refine ⟨(wrap_iff ..).mpr ⟨⟨lo,(mem_matches ..).mp ma⟩,⟨hi,(mem_matches ..).mp mz⟩,
      az,eq,ih⟩,by simp [len]⟩

private theorem trace_complete (x y : List α) (score)
    (saved : ∀ s ∈ shells x (matchGrid x y), ∃ r, Optimal x y (some s) r ∧ r.length = score s)
    (k : ℕ) (b c) (ok : Optimal x y b c) (len : c.length = k) :
    c ∈ traceAt (matchGrid x y) (shells x (matchGrid x y)) score k b := by
  match k with
  | 0 => obtain rfl := List.length_eq_zero_iff.mp len; exact .head _
  | 1 =>
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨lo,eq⟩ := ok.1.1 p (.head _)
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨(mem_matches ..).mpr eq,decide_eq_true lo⟩,rfl⟩
  | k+2 =>
    obtain _|⟨a,rest⟩ := c
    · simp at len
    rcases rest.eq_nil_or_concat' with rfl|⟨mid,z,rfl⟩
    · simp at len
    have sz : mid.length = k := by simp at len; omega
    obtain ⟨l,r,lt,eq,gm⟩ := (wrap_iff ..).mp ok.1
    have member := (mem_shells x (matchGrid x y) a z).mpr
      ⟨(mem_matches ..).mpr l.2,(mem_matches ..).mpr r.2,lt,eq⟩
    have inner : Optimal x y (some (a,z)) mid := by
      refine ⟨gm,?_⟩; intro u hu
      have le := ok.2 _ ((wrap_iff x y b a z u).mpr ⟨l,r,lt,eq,hu⟩)
      simpa using le
    obtain ⟨w,sw,ws⟩ := saved _ member
    have tight : score (a,z) = k := by
      have p := inner.2 w sw.1; have q := sw.2 mid gm; omega
    refine List.mem_flatMap.mpr
      ⟨(a,z),List.mem_filter.mpr ⟨member,decide_eq_true ⟨l.1,r.1,tight⟩⟩,?_⟩
    exact List.mem_map.mpr ⟨mid,trace_complete x y score saved k _ _ inner sz,rfl⟩

/-- **Enumerate all longest positional alignments.** First solve for the global length
and the interior lengths. A wrapping branch is taken only if its saved interior is
exactly two shorter. Distinct pairs of index lists may spell the same optimum word.

Source: tight-shell enumeration derived here from the matched-position optimality theorem. -/
def alignments (x y : List α) : Finset (List (Pos x.length y.length)) :=
  let ps := matchGrid x y; let ss := shells x ps; let T := table ps ss x.length
  let read := fun s => (T.lookup s).getD []
  (traceAt ps ss (fun s => (read s).length) (step ps ss none read).length none).toFinset

/-- **The optional traceback neither loses nor adds a maximizing alignment.** Membership
is characterized by feasible original positions and dominance over every feasible chain.
In particular empty inputs have one empty alignment, not zero solutions.

Source: soundness and completeness of tight-shell traceback proved here. -/
theorem mem_alignments (x y : List α) (c) : c ∈ alignments x y ↔ Optimal x y none c := by
  let ps := matchGrid x y; let ss := shells x ps; let T := table ps ss x.length
  let score := fun s => ((T.lookup s).getD []).length
  let best := query x y none; have opt := query_spec x y none
  change c ∈ (traceAt ps ss score best.length none).toFinset ↔ _
  rw [List.mem_toFinset]; constructor
  · intro h; obtain ⟨ok,len⟩ := trace_sound x y score _ _ _ h
    exact ⟨ok,fun q g => (opt.2 q g).trans_eq len.symm⟩
  · intro ok; refine trace_complete x y score ?_ _ _ _ ok ?_
    · intro s ms; have h := s.2.1.isLt
      exact ⟨_,table_spec x y x.length s ms (by unfold width; omega),rfl⟩
    · exact le_antisymm (opt.2 _ ok.1) (ok.2 _ opt.1)

/-- **All distinct longest common palindromic words.** Taking an image removes repeated
spellings; it does not identify different words of the same maximum length.

Source: projection from all maximizing original-position certificates here. -/
def words (x y : List α) := (alignments x y).image (spell x)

/-- **A spelling is enumerated exactly when it is a common palindrome of optimal length.**

Source: projection and the ordinary sublist bridge proved here. -/
theorem mem_words (x y w : List α) : w ∈ words x y ↔
    w.Palindrome ∧ w <+ x ∧ w <+ y ∧ w.length = (solve x y).1.length := by
  constructor
  · intro mem; obtain ⟨c,mc,rfl⟩ := Finset.mem_image.mp mem
    have opt := (mem_alignments ..).mp mc; obtain ⟨p,hx,hy⟩ := (good_iff_word ..).mpr ⟨_,opt.1,rfl⟩
    have other := query_spec x y none
    refine ⟨p,hx,hy,?_⟩; simpa [solve,spell] using le_antisymm (other.2 _ opt.1) (opt.2 _ other.1)
  · rintro ⟨p,a,b,len⟩; obtain ⟨c,g,rfl⟩ := (good_iff_word ..).mp ⟨p,a,b⟩
    apply Finset.mem_image.mpr; refine ⟨c,(mem_alignments ..).mpr ⟨g,?_⟩,rfl⟩
    have eq : c.length = (query x y none).length := by simpa [spell,solve] using len
    intro q h; exact ((query_spec x y none).2 q h).trans_eq eq.symm

end Cslib.Algorithms.Lean.CommonPalindrome
