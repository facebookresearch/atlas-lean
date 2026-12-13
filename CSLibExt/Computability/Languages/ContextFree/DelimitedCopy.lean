/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Pumping

/-!
# The delimited binary copy language
-/

@[expose] public section

namespace Cslib.Language

/-- **Delimited binary copy language.** Its words are exactly $u\mathbin{;}u$ for binary words
$u$, including the one-letter word $\mathtt{;}$ when $u$ is empty. The letters $0$ and $1$ are
represented by `some false` and `some true`; the separator is `none`.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The marked binary copy language and the
representation of its separator are defined here. -/
def delimitedCopy : Language (Option Bool) :=
  {w | ∃ u : List Bool, w = u.map some ++ none :: u.map some}

/-- **Equality on separated binary inputs.** For binary words $u$ and $v$, the word
$u\mathbin{;}v$ belongs to the delimited copy language if and only if $u=v$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The membership criterion for two fields
separated by one marker is proved here. -/
@[simp] theorem mem_delimitedCopy_iff {u v : List Bool} :
    u.map some ++ none :: v.map some ∈ delimitedCopy ↔ u = v := by
  constructor
  · rintro ⟨t, ht⟩
    have hlen : u.length = t.length := by
      simpa [List.idxOf_append] using congrArg (List.idxOf none) ht
    obtain ⟨hleft, hright⟩ := List.append_inj ht (by simpa using hlen)
    have inj := List.map_injective_iff.mpr (@Option.some_injective Bool)
    exact (inj hleft).trans (inj (List.cons.inj hright).2).symm
  · rintro rfl
    exact ⟨u, rfl⟩

private abbrev frame (a : List (Option Bool)) := a ++ [none] ++ a

private theorem prefix_frame (a : List (Option Bool)) : a <+: frame a :=
  (List.prefix_append a [none]).trans (List.prefix_append _ _)

-- A common prefix cannot include the earlier separator: at that position the longer
-- half still contains a bit. Thus it is a prefix of the shorter half itself.
private theorem prefix_shorter {a b p : List (Option Bool)} (ha : none ∉ a)
    (hlt : b.length < a.length) (hpa : p <+: frame a) (hpb : p <+: frame b) : p <+: b := by
  apply List.prefix_of_prefix_length_le hpb (prefix_frame b)
  by_contra! h
  have hmark : b ++ [none] <+: p :=
    List.prefix_of_prefix_length_le (List.prefix_append _ _) hpb (by simp; omega)
  have hin : b ++ [none] <+: a :=
    List.prefix_of_prefix_length_le (hmark.trans hpa) (prefix_frame a) (by simp; omega)
  exact ha (hin.subset (by simp))

private theorem reverse_frame (a : List (Option Bool)) : (frame a).reverse = frame a.reverse := by
  simp [frame, List.reverse_append, List.append_assoc]

private theorem suffix_shorter {a b s : List (Option Bool)} (ha : none ∉ a)
    (hlt : b.length < a.length) (hsa : s <:+ frame a) (hsb : s <:+ frame b) : s <:+ b :=
  List.reverse_prefix.mp (prefix_shorter (by simpa using ha) (by simpa using hlt)
    (reverse_frame a ▸ hsa.reverse) (reverse_frame b ▸ hsb.reverse))

-- Disjoint letters in the two runs force the common half to have room for both.
private theorem runs_fit {b : List (Option Bool)} {n : ℕ}
    (h₁ : List.replicate n (some true) <+: b) (h₀ : List.replicate n (some false) <:+ b) :
    n + n ≤ b.length := by
  obtain ⟨t, rfl⟩ := h₁
  have hc := h₀.count_le (some false)
  simp [List.count_append, List.count_replicate] at hc
  have := List.count_le_length (a := some false) (l := t)
  simp only [List.length_append, List.length_replicate]
  omega

/-- **The delimited binary copy language is not context-free.** No context-free grammar over
$\{0,1,\mathtt{;}\}$ generates exactly the words $u\mathbin{;}u$ with $u\in\{0,1\}^*$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. A. Maheshwari and M. Smid, *Introduction
to Theory of Computation* (29 August 2024), §3.8.2, second example, pp. 129–131,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The example proves
non-context-freeness for two equal binary fields placed directly next to each other. The
non-context-freeness of the version with a mandatory separator is proved here. -/
theorem delimitedCopy_not_isContextFree : ¬ delimitedCopy.IsContextFree := by
  intro hCF
  obtain ⟨n, -, pump⟩ := IsContextFree.pumping hCF
  let ones := List.replicate n (some true)
  let zeros := List.replicate n (some false)
  let a := ones ++ zeros
  have ha : none ∉ a := by simp [a, ones, zeros, List.mem_replicate]
  have hlen : a.length = n + n := by simp [a, ones, zeros]
  have hw : frame a ∈ delimitedCopy := by
    refine ⟨List.replicate n true ++ List.replicate n false, ?_⟩
    simp [frame, a, ones, zeros, List.append_assoc]
  obtain ⟨u, v, x, y, z, hsplit, hne, hshort, hpump⟩ :=
    pump (frame a) hw (by simp [frame, hlen]; omega)
  obtain ⟨t, ht⟩ := hpump 0
  let b := t.map some
  have hdown : u ++ x ++ z = frame b := by
    simpa [frame, b, List.append_assoc] using ht
  have hfull := congrArg List.length hsplit
  have hsmall := congrArg List.length hdown
  have hpos : 0 < (v ++ y).length := List.length_pos_iff.mpr hne
  simp only [frame, List.length_append, List.length_singleton] at hfull hsmall hshort hpos
  have hlt : b.length < a.length := by omega
  have hup : u <+: frame a := ⟨v ++ x ++ y ++ z, by simpa [List.append_assoc] using hsplit.symm⟩
  have hzs : z <:+ frame a := ⟨_, hsplit.symm⟩
  have hu : u <+: b := prefix_shorter ha hlt hup ⟨x ++ z, by simpa [List.append_assoc] using hdown⟩
  have hz : z <:+ b := suffix_shorter ha hlt hzs ⟨_, hdown⟩
  -- The short pumping window leaves the initial run of ones and the final run of zeros intact.
  have huLen := hu.length_le
  have hzLen := hz.length_le
  have hp : ones <+: frame a := (List.prefix_append ones zeros).trans (prefix_frame a)
  have hs : zeros <:+ frame a := (List.suffix_append ones zeros).trans (List.suffix_append _ _)
  have h₁ : ones <+: u := List.prefix_of_prefix_length_le hp hup (by simp [ones]; omega)
  have h₀ : zeros <:+ z := List.suffix_of_suffix_length_le hs hzs (by simp [zeros]; omega)
  have := runs_fit (h₁.trans hu) (h₀.trans hz)
  omega

end Cslib.Language
