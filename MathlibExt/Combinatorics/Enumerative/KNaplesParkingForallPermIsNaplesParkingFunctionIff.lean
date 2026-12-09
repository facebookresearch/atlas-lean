/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Combinatorics.Enumerative.AscendingNaplesPath
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.List.GetD

/-!
# Every rearrangement of a Naples parking preference

For valid preferences, successful parking in ascending order implies successful parking in
every arrival order. Together with the monotone characterization, this gives the criterion
that every negative prefix of the preference path recovers to a strictly positive height
within twice the backward allowance.

## References

* J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
  *Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
  Article A44, Corollary 2.7 (published as Corollary 1).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem path_perm {n : ℕ} (α : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    preferencePath (α ∘ σ) = preferencePath α := by
  classical
  have hc (s : ℕ) :
      (Finset.univ.filter fun i => (α ∘ σ) i = s + 1).card =
        (Finset.univ.filter fun i => α i = s + 1).card := by
    apply Finset.card_bij (fun i _ => σ i)
    · intro i hi
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hi
    · intro i _ j _ hij
      exact σ.injective hij
    · intro j hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.apply_symm_apply] using hj
  unfold preferencePath
  simp only [hc]

private theorem spot_congr {n k a : ℕ} {old new : List ℕ}
    (h : ∀ t, t ∈ old ↔ t ∈ new) : naplesSpot n k old a = naplesSpot n k new a := by
  unfold naplesSpot
  simp only [h]

private theorem park_congr {n k : ℕ} {old new : List ℕ}
    (h : ∀ t, t ∈ old ↔ t ∈ new) (prefs : List ℕ) :
    (naplesPark n k old prefs).isSome = (naplesPark n k new prefs).isSome := by
  induction prefs generalizing old new with
  | nil => rfl
  | cons a prefs ih =>
    simp only [naplesPark, spot_congr h]
    cases naplesSpot n k new a with
    | none => rfl
    | some s =>
      simp only [Option.bind_some]
      exact ih (fun t => by simp only [List.mem_cons, h])

private theorem spot_add {n k a s t : ℕ} {occ : List ℕ}
    (ha : 1 ≤ a ∧ a ≤ n) (hs : naplesSpot n k occ a = some s) (hst : s ≠ t) :
    naplesSpot n k (t :: occ) a = some s := by
  have hx := naplesSpot_spec k occ ha
  rw [hs] at hx
  have hf : s ∉ t :: occ := by simp only [List.mem_cons, not_or]; exact ⟨hst, hx.1.2.2⟩
  have hy := naplesSpot_spec k (t :: occ) ha
  cases hd : naplesSpot n k (t :: occ) a with
  | none =>
    rw [hd] at hy
    have := hy s hx.1.1 hx.1.2.1 hf
    omega
  | some u =>
    rw [hd] at hy
    have hu : u ∉ occ := fun h => hy.1.2.2 (List.mem_cons_of_mem _ h)
    have he : u = s := by
      by_cases hsa : s ≤ a
      · have h₁ := hy.2.2.1 s hx.1.1 hx.1.2.1 hf hx.2.1 hsa
        have h₂ := hx.2.2.1 u hy.1.1 hy.1.2.1 hu hy.2.1 h₁.2
        omega
      · have hua : a < u := by
          by_contra! h
          have := hx.2.2.1 u hy.1.1 hy.1.2.1 hu hy.2.1 h
          omega
        have h₁ := hx.2.2.2 u hy.1.1 hy.1.2.1 hu hua
        have h₂ := hy.2.2.2 s hx.1.1 hx.1.2.1 hf (by omega)
        omega
    simp only [he]

private theorem spot_mono {n k a b y : ℕ} {occ : List ℕ}
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) (hab : a ≤ b)
    (hy : naplesSpot n k occ b = some y) :
    ∃ x, naplesSpot n k occ a = some x ∧ x ≤ y := by
  have hs := naplesSpot_spec k occ hb
  rw [hy] at hs
  have ht := naplesSpot_spec k occ ha
  cases hx : naplesSpot n k occ a with
  | none =>
    rw [hx] at ht
    have := ht y hs.1.1 hs.1.2.1 hs.1.2.2
    omega
  | some x =>
    rw [hx] at ht
    refine ⟨x, rfl, ?_⟩
    by_cases hya : y ≤ a
    · have h₁ := ht.2.2.1 y hs.1.1 hs.1.2.1 hs.1.2.2 (by omega) hya
      have h₂ := hs.2.2.1 x ht.1.1 ht.1.2.1 ht.1.2.2 (by omega) (by omega)
      exact h₂.1
    · exact ht.2.2.2 y hs.1.1 hs.1.2.1 hs.1.2.2 (by omega)

private theorem park_length {n k : ℕ} {occ final : List ℕ} {prefs : List ℕ}
    (h : naplesPark n k occ prefs = some final) :
    final.length = occ.length + prefs.length := by
  induction prefs generalizing occ with
  | nil =>
    have he : occ = final := Option.some.inj h
    subst final
    simp
  | cons a prefs ih =>
    simp only [naplesPark] at h
    obtain ⟨s, _, ht⟩ := Option.bind_eq_some_iff.mp h
    have := ih ht
    simp only [List.length_cons] at this ⊢
    omega

private theorem park_keeps_prefix {n k : ℕ} {occ final : List ℕ} {prefs : List ℕ}
    (h : naplesPark n k occ prefs = some final) :
    final.reverse.take occ.length = occ.reverse := by
  induction prefs generalizing occ with
  | nil =>
    have he : occ = final := Option.some.inj h
    subst final
    simp
  | cons a prefs ih =>
    simp only [naplesPark] at h
    obtain ⟨s, _, ht⟩ := Option.bind_eq_some_iff.mp h
    have he := congrArg (List.take occ.length) (ih ht)
    have hr : occ.reverse.take occ.length = occ.reverse := by
      simpa only [List.length_reverse] using List.take_length (l := occ.reverse)
    simpa only [List.length_cons, List.reverse_cons, List.take_take,
      Nat.min_eq_left (Nat.le_succ _), List.take_append, List.length_reverse,
      Nat.sub_self, List.take_zero, List.append_nil, hr] using he

private theorem spot_exists_of_add {n k a t y : ℕ} {occ : List ℕ}
    (ha : 1 ≤ a ∧ a ≤ n) (hy : naplesSpot n k (t :: occ) a = some y) :
    ∃ x, naplesSpot n k occ a = some x := by
  have hs := naplesSpot_spec k (t :: occ) ha
  rw [hy] at hs
  have ht := naplesSpot_spec k occ ha
  cases hx : naplesSpot n k occ a with
  | some x => exact ⟨x, rfl⟩
  | none =>
    rw [hx] at ht
    have := ht y hs.1.1 hs.1.2.1 (fun h => hs.1.2.2 (List.mem_cons_of_mem _ h))
    omega

private theorem park_swap {n k a b : ℕ} {p s : List ℕ}
    (hlen : (p ++ a :: b :: s).length = n)
    (hvalid : ∀ t ∈ p ++ a :: b :: s, 1 ≤ t ∧ t ≤ n) (hab : a ≤ b)
    (hrun : (naplesPark n k [] (p ++ a :: b :: s)).isSome) :
    (naplesPark n k [] (p ++ b :: a :: s)).isSome := by
  have ha := hvalid a (by simp)
  have hb := hvalid b (by simp)
  obtain ⟨final, hd⟩ := Option.isSome_iff_exists.mp hrun
  have hdall := hd
  rw [naplesPark_append] at hd
  obtain ⟨occ, hp, hd⟩ := Option.bind_eq_some_iff.mp hd
  simp only [naplesPark] at hd
  obtain ⟨x, hx, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨y, hy, ht⟩ := Option.bind_eq_some_iff.mp hd
  have hocc : occ.length = p.length := by simpa using park_length hp
  obtain ⟨u, hu⟩ := spot_exists_of_add hb hy
  have finish (v : ℕ) (hv : naplesSpot n k (u :: occ) a = some v)
      (hs : (naplesPark n k (v :: u :: occ) s).isSome) :
      (naplesPark n k [] (p ++ b :: a :: s)).isSome := by
    simp only [naplesPark_append, hp, Option.bind_some, naplesPark, hu, hv]
    exact hs
  by_cases hux : u = x
  · subst u
    obtain ⟨v, hv, hvy⟩ := spot_mono ha hb hab hy
    apply finish v hv
    by_cases hveq : v = y
    · subst v
      simpa only [ht] using (show (some final : Option (List ℕ)).isSome from rfl)
    · have hvlt : v < y := lt_of_le_of_ne hvy hveq
      let prefs := p ++ a :: b :: s
      let α : Fin n → ℕ := fun j => prefs[j.val]'(by simpa only [prefs, hlen] using j.isLt)
      have hαl : List.ofFn α = prefs := by
        apply List.ext_getElem
        · simpa only [List.length_ofFn] using hlen.symm
        · intro j hj hj'
          simp only [List.getElem_ofFn, α]
      have hα : ∀ j, 1 ≤ α j ∧ α j ≤ n := fun j =>
        hvalid _ (List.getElem_mem (by simpa only [prefs, hlen] using j.isLt))
      let d := final.reverse
      have hdf : naplesPark n k [] (List.ofFn α) = some d.reverse := by
        simpa only [hαl, prefs, d, List.reverse_reverse] using hdall
      have hdpre : d.take (p.length + 2) = occ.reverse ++ [x, y] := by
        have hpref := park_keeps_prefix ht
        simpa only [List.length_cons, hocc, Nat.add_assoc, List.reverse_cons,
          List.append_assoc, List.singleton_append] using hpref
      have hgety : d.getD (p.length + 1) 0 = y := by
        have := congrArg (fun l : List ℕ => l.getD (p.length + 1) 0) hdpre
        simpa [List.getD_eq_getElem?_getD, List.getElem?_take,
          List.getElem?_append, hocc] using this
      have hvspec := naplesSpot_spec k (x :: occ) ha
      rw [hv] at hvspec
      have hneq : ∀ j < p.length + 2, j ≠ p.length + 1 → d.getD j 0 ≠ v := by
        intro j hj _ heq
        have hjlen : j < (d.take (p.length + 2)).length := by
          rw [hdpre]
          simp only [List.length_append, List.length_reverse, hocc, List.length_cons,
            List.length_nil]
          omega
        have hjget : (d.take (p.length + 2))[j] = v := by
          rw [← List.getD_eq_getElem _ 0 hjlen]
          simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hj] using heq
        have hmem : v ∈ d.take (p.length + 2) := hjget ▸ List.getElem_mem hjlen
        rw [hdpre] at hmem
        simp only [List.mem_append, List.mem_reverse, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with ho | hx | hy
        · exact hvspec.1.2.2 (List.mem_cons_of_mem _ ho)
        · exact hvspec.1.2.2 (by simp [hx])
        · exact hveq hy
      have hrest := naplesPark_drop_set_isSome (k := k) hα hdf
        (l := p.length + 1) (i := p.length + 2) (q := v) (by omega)
        (by simp only [List.length_append, List.length_cons] at hlen; omega)
        hvspec.1.1 (by rw [hgety]; exact hvlt) hneq
      have hsdrop : (List.ofFn α).drop (p.length + 2) = s := by
        rw [hαl]
        simp [prefs, List.drop_append]
      rw [hdpre, hsdrop] at hrest
      have hset : (occ.reverse ++ [x, y]).set (p.length + 1) v = occ.reverse ++ [x, v] := by
        rw [List.set_append_right _ _ (by simp [hocc])]
        simp [hocc]
      rw [hset] at hrest
      rw [park_congr (old := v :: x :: occ) (new := occ.reverse ++ [x, v])
        (fun t => by
          simp only [List.mem_cons, List.mem_append, List.mem_reverse,
            List.not_mem_nil, or_false]
          tauto)]
      exact hrest
  · have hyu := spot_add hb hu hux
    have huy : u = y := Option.some.inj (hyu.symm.trans hy)
    subst u
    have hxy : x ≠ y := by simpa only [ne_eq, eq_comm] using hux
    apply finish x (spot_add ha hx hxy)
    rw [park_congr (old := x :: y :: occ) (new := y :: x :: occ)
      (fun t => by simp only [List.mem_cons]; tauto), ht]
    rfl

private theorem park_orderedInsert {n k a : ℕ} (s p : List ℕ)
    (hlen : (p ++ a :: s).length = n)
    (hvalid : ∀ t ∈ p ++ a :: s, 1 ≤ t ∧ t ≤ n)
    (hrun : (naplesPark n k [] (p ++ List.orderedInsert (· ≤ ·) a s)).isSome) :
    (naplesPark n k [] (p ++ a :: s)).isSome := by
  induction s generalizing p with
  | nil => simpa only [List.orderedInsert_nil] using hrun
  | cons b s ih =>
    by_cases hab : a ≤ b
    · simpa only [List.orderedInsert_cons_of_le _ _ hab] using hrun
    · have hs : (naplesPark n k [] ((p ++ [b]) ++ a :: s)).isSome := by
        apply ih (p ++ [b])
        · simpa [List.length_append, Nat.add_assoc] using hlen
        · intro t ht
          apply hvalid
          simp only [List.mem_append, List.mem_cons] at ht ⊢
          tauto
        · simpa only [List.orderedInsert_of_not_le _ _ hab, List.append_assoc,
            List.singleton_append] using hrun
      apply park_swap (a := b) (b := a)
        (by simpa only [List.length_append, List.length_cons] using hlen)
      · intro t ht
        apply hvalid
        simp only [List.mem_append, List.mem_cons] at ht ⊢
        tauto
      · omega
      · simpa only [List.append_assoc, List.singleton_append] using hs

private theorem park_of_insertionSort {n k : ℕ} (s p : List ℕ)
    (hlen : (p ++ s).length = n) (hvalid : ∀ t ∈ p ++ s, 1 ≤ t ∧ t ≤ n)
    (hrun : (naplesPark n k [] (p ++ s.insertionSort (· ≤ ·))).isSome) :
    (naplesPark n k [] (p ++ s)).isSome := by
  induction s generalizing p with
  | nil => simpa only [List.insertionSort_nil] using hrun
  | cons a s ih =>
    have hperm := List.perm_insertionSort (· ≤ ·) s
    have hhead : (naplesPark n k [] (p ++ a :: s.insertionSort (· ≤ ·))).isSome := by
      apply park_orderedInsert
      · simpa only [List.length_append, List.length_cons, hperm.length_eq] using hlen
      · intro t ht
        apply hvalid
        simpa only [List.mem_append, List.mem_cons, hperm.mem_iff] using ht
      · simpa only [List.insertionSort_cons] using hrun
    have htail := ih (p ++ [a])
      (by simpa only [List.append_assoc, List.singleton_append] using hlen)
      (by simpa only [List.append_assoc, List.singleton_append] using hvalid)
      (by simpa only [List.append_assoc, List.singleton_append] using hhead)
    simpa only [List.append_assoc, List.singleton_append] using htail

private theorem park_of_sorted {n k : ℕ} {α : Fin n → ℕ}
    (hα : ∀ i, 1 ≤ α i ∧ α i ≤ n)
    (hs : IsNaplesParkingFunction k (α ∘ Tuple.sort α)) (σ : Equiv.Perm (Fin n)) :
    IsNaplesParkingFunction k (α ∘ σ) := by
  have hp : (List.ofFn (α ∘ σ)).insertionSort (· ≤ ·) = List.ofFn (α ∘ Tuple.sort α) := by
    apply ((List.perm_insertionSort (· ≤ ·) (List.ofFn (α ∘ σ))).trans
      ((σ.ofFn_comp_perm α).trans ((Tuple.sort α).ofFn_comp_perm α).symm)).eq_of_pairwise'
        (α := ℕ) (r := (· ≤ ·))
    · exact List.pairwise_insertionSort (· ≤ ·) _
    · exact (Tuple.monotone_sort α).sortedLE_ofFn.pairwise
  refine ⟨fun i => hα (σ i), ?_⟩
  have hv : ∀ t ∈ [] ++ List.ofFn (α ∘ σ), 1 ≤ t ∧ t ≤ n := by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa only [List.nil_append] using ht)
    exact hα (σ i)
  simpa only [List.nil_append] using park_of_insertionSort (List.ofFn (α ∘ σ)) []
    (by simp) hv (by simpa only [List.nil_append, hp] using hs.2)

/-- **When every rearrangement of a preference is $k$-Naples.** Let
$\alpha = (a_1, \dots, a_n) \in \{1, \dots, n\}^n$ and let $P$ be its lattice path: for each
spot $s = 1, \dots, n$ in turn, one Up step for every car preferring $s$, then one Down step
(this is also the lattice path of the ascending rearrangement of $\alpha$). The height of $P$
after $m$ steps is the number of Up steps minus the number of Down steps among its first $m$
steps. Then every rearrangement of $\alpha$ is a $k$-Naples parking function if and only if,
for every $i$ with $1 \le i \le 2n$ such that the height of $P$ after $i$ steps is negative,
there is a $j$ with $i < j \le i + 2k$ and $j \le 2n$ such that the height of $P$ after $j$
steps is positive.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Corollary 2.7 (published as Corollary 1). -/
public theorem forall_perm_isNaplesParkingFunction_iff {n k : ℕ} {α : Fin n → ℕ}
    (hα : ∀ i, 1 ≤ α i ∧ α i ≤ n) :
    (∀ σ : Equiv.Perm (Fin n), IsNaplesParkingFunction k (α ∘ σ)) ↔
      ∀ i < 2 * n, latticeHeight (preferencePath α) (i + 1) < 0 →
        ∃ j, i + 1 < j ∧ j ≤ i + 1 + 2 * k ∧ j ≤ 2 * n ∧
          0 < latticeHeight (preferencePath α) j := by
  have hsorted := isNaplesParkingFunction_iff_of_monotone
    (k := k) (α := α ∘ Tuple.sort α) (fun i => hα (Tuple.sort α i)) (Tuple.monotone_sort α)
  rw [path_perm] at hsorted
  exact ⟨fun h => hsorted.mp (h (Tuple.sort α)), fun h => park_of_sorted hα (hsorted.mpr h)⟩

end

end MetaMathlibExt
