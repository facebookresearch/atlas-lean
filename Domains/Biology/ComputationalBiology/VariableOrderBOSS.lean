/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import MathlibExt.Combinatorics.Words.VariableOrderDeBruijn

import Mathlib.Data.Finset.Prod

/-!
# Variable-order BOSS de Bruijn graphs of DNA reads

A BOSS matrix of a DNA de Bruijn graph is written over the four bases together with a sentinel
`$`, ordered `$ < A < C < G < T` (`Symbol`). This file specializes the variable-order BOSS
development of `MathlibExt.Combinatorics.Words.VariableOrderDeBruijn` to that alphabet and connects
it with the de Bruijn multigraph of a read (`Cslib.Bioinformatics.Assembly.DeBruijn`).

## Main results

* `length_le_four_mul`: a BOSS matrix of order `K` over `Symbol` in which a row with last
  character `$` is the only row of its label (`IsSentinelExclusive`) has at most `4 n` rows, where
  `n` is the number of distinct labels: the source's bound `σ n` with `σ = 4`.
* `forward_kmerEdge`: for a nonempty `(K + 1)`-mer `w` whose row `(w.dropLast, a)`, with `a` the
  last letter of `w`, belongs to the matrix and whose suffix `w.tail` labels a node, `forward`
  follows the de Bruijn edge `kmerEdge w` of `w`.
* `forward_shorter_deBruijnEdges`: if the matrix contains the row of every `(K + 1)`-mer of every
  read, the reads contain no sentinel, and every base `a` satisfies `HasTargets M a`, then every
  edge `(p, q)` of the de Bruijn multigraph of order `K + 1` of a read gives, for every `k ≤ K`, an
  edge of the order-`k` graph of the matrix from `shorter p k` to `shorter q k`.

## References

* C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
  graphs*, arXiv:1411.2718 (2014), Sections 2, 3 and 4.
* P. A. Pevzner, H. Tang and M. S. Waterman, *An Eulerian path approach to DNA fragment
  assembly*, Proc. Natl. Acad. Sci. USA 98 (2001), 9748–9753.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.VariableOrderBOSS

open MetaMathlibExt.VariableOrderBOSS Cslib.Bioinformatics.Assembly.DeBruijn
open scoped List

/-- **Sentinel-extended DNA alphabet.** The symbols of a DNA BOSS matrix: the sentinel `$`
(`sentinel`) and the four bases `A`, `C`, `G`, `T`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
inductive Symbol where
  | sentinel
  | A
  | C
  | G
  | T
  deriving DecidableEq, Repr

namespace Symbol

/-- **Rank of a symbol.** The rank of `$, A, C, G, T` is `0, 1, 2, 3, 4` respectively.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
def toNat : Symbol → ℕ
  | sentinel => 0
  | A => 1
  | C => 2
  | G => 3
  | T => 4

/-- **The rank of a symbol determines it.** Distinct symbols among `$, A, C, G, T` have distinct
ranks.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

instance : LinearOrder Symbol :=
  LinearOrder.lift' toNat toNat_injective

instance : Fintype Symbol :=
  ⟨{sentinel, A, C, G, T}, fun x => by cases x <;> simp⟩

end Symbol

/-- **Rows ending with `$` are alone in their node.** `IsSentinelExclusive M` holds when every row
of `M` that shares its label with a row whose last character is the sentinel `$` also has last
character `$`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
def IsSentinelExclusive (M : List (List Symbol × Symbol)) : Prop :=
  ∀ r ∈ M, r.2 = .sentinel → ∀ s ∈ M, s.1 = r.1 → s.2 = .sentinel

instance (M : List (List Symbol × Symbol)) : Decidable (IsSentinelExclusive M) :=
  inferInstanceAs (Decidable (∀ r ∈ M, r.2 = .sentinel → ∀ s ∈ M, s.1 = r.1 → s.2 = .sentinel))

/-- **Row of a `(K + 1)`-mer.** The row `(w.dropLast, w.getLastD $)` of a word `w`: its label is
`w` without its last letter and its last character is the last letter of `w` (`$` for the empty
word).

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Sections 2 and 3. -/
def kmerRow (w : List Symbol) : List Symbol × Symbol :=
  (w.dropLast, w.getLastD .sentinel)

/-- **A DNA BOSS matrix with `n` nodes has at most `4 n` rows.** Let `M` be a BOSS matrix of order
`K` over `Symbol` in which every row sharing its label with a row whose last character is `$` also
ends with `$` (`IsSentinelExclusive M`). Then the number of rows of `M` is at most `4` times the
number of distinct labels of its rows.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Section 3. -/
theorem length_le_four_mul {K : ℕ} {M : List (List Symbol × Symbol)} (hM : IsBOSSMatrix K M)
    (hS : IsSentinelExclusive M) : M.length ≤ 4 * (M.map Prod.fst).toFinset.card := by
  classical
  have hnd : M.Nodup := hM.sorted.imp fun {r s} h e => by
    subst e
    rcases h with h | ⟨_, h⟩
    · exact List.lt_irrefl _ h
    · exact lt_irrefl _ h
  let B : Finset Symbol := {.A, .C, .G, .T}
  let f : List Symbol × Symbol → List Symbol × Symbol := fun r =>
    (r.1, if r.2 = .sentinel then .A else r.2)
  have hinj : Set.InjOn f M.toFinset := by
    intro r hr s hs hrs
    simp only [Finset.mem_coe, List.mem_toFinset] at hr hs
    simp only [f, Prod.mk.injEq] at hrs
    obtain ⟨h1, h2⟩ := hrs
    have h2' : r.2 = s.2 := by
      by_cases hr2 : r.2 = .sentinel
      · rw [hr2, hS r hr hr2 s hs h1.symm]
      · by_cases hs2 : s.2 = .sentinel
        · exact absurd (hS s hs hs2 r hr h1) hr2
        · simpa [hr2, hs2] using h2
    exact Prod.ext h1 h2'
  rw [← List.toFinset_card_of_nodup hnd, mul_comm]
  have hB : B.card = 4 := by decide
  rw [← hB, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn f (fun r hr => ?_) hinj
  simp only [Finset.mem_coe, List.mem_toFinset] at hr
  simp only [Finset.mem_coe, Finset.mem_product, List.mem_toFinset, List.mem_map, f]
  refine ⟨⟨r, hr, rfl⟩, ?_⟩
  by_cases h : r.2 = .sentinel
  · simp [h, B]
  · simp only [h, ↓reduceIte, B, Finset.mem_insert, Finset.mem_singleton]
    cases hr2 : r.2 <;> simp_all

private theorem length_rtake' (l : List Symbol) (k : ℕ) :
    (l.rtake k).length = min k l.length := by
  rw [List.rtake, List.length_drop]
  omega

private theorem rtake_suffix' (l : List Symbol) (k : ℕ) : l.rtake k <:+ l :=
  List.drop_suffix _ _

private theorem dropLast_append_getLast' {w : List Symbol} (hw : w ≠ []) :
    w.dropLast ++ [w.getLast hw] = w :=
  List.dropLast_append_getLast hw

/-- **`forward` follows the de Bruijn edge of a `(K + 1)`-mer.** Let `w` be a nonempty word over
`Symbol` with last letter `a` such that the row `(w.dropLast, a)` belongs to the matrix `M` and
`w.tail` labels a node of `M`. Then, writing `kmerEdge w = (w.dropLast, w.tail)` for the de Bruijn
edge of `w`, `forward M (kmerEdge w).1 a = some (kmerEdge w).2`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Sections 2 and 3. -/
theorem forward_kmerEdge {M : List (List Symbol × Symbol)} {w : List Symbol} (hw : w ≠ [])
    (hrow : (w.dropLast, w.getLast hw) ∈ M) (htail : IsNode M w.tail) :
    forward M (kmerEdge w).1 (w.getLast hw) = some (kmerEdge w).2 := by
  have htgt : (w.dropLast ++ [w.getLast hw]).rtake w.dropLast.length = w.tail := by
    rw [dropLast_append_getLast' hw, List.length_dropLast, List.rtake, ← List.drop_one]
    congr 1
    have : 0 < w.length := List.length_pos_iff.mpr hw
    omega
  have hc : HasEdge M w.dropLast (w.getLast hw) ∧
      IsNode M ((w.dropLast ++ [w.getLast hw]).rtake w.dropLast.length) :=
    ⟨⟨_, hrow, List.suffix_refl _, rfl⟩, by rw [htgt]; exact htail⟩
  change forward M w.dropLast (w.getLast hw) = some w.tail
  unfold forward
  exact (ite_eq_left_iff.mpr fun h => absurd hc h).trans (congrArg some htgt)

private theorem mem_kmers {k : ℕ} {s w : List Symbol} (hw : w ∈ kmers k s) :
    w.length = k ∧ ∀ x ∈ w, x ∈ s := by
  simp only [kmers, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  refine ⟨?_, fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)⟩
  simp only [List.length_take, List.length_drop]
  omega

/-- **Read edges project to edges of every lower order.** Let `M` be a list of rows over `Symbol`
and `K` a natural number. Let `reads` be a list of reads with no sentinel letter such that, for
every read `s` and every `(K + 1)`-mer `w` of `s`, the row `kmerRow w` belongs to `M`, and such
that every base `a ≠ $` satisfies `HasTargets M a`. Then for every read `s`, every edge `e` of the
de Bruijn multigraph `deBruijnEdges (K + 1) s` and every `k ≤ K`, some letter `a` satisfies
`forward M (shorter e.1 k) a = some (shorter e.2 k)`.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn
graphs*, arXiv:1411.2718 (2014), Sections 2, 3 and 4. -/
theorem forward_shorter_deBruijnEdges {M : List (List Symbol × Symbol)} {K : ℕ}
    {reads : List (List Symbol)} (hsent : ∀ s ∈ reads, Symbol.sentinel ∉ s)
    (hrows : ∀ s ∈ reads, ∀ w ∈ kmers (K + 1) s, kmerRow w ∈ M)
    (htgt : ∀ a, a ≠ Symbol.sentinel → HasTargets M a) :
    ∀ s ∈ reads, ∀ e ∈ deBruijnEdges (K + 1) s, ∀ k ≤ K,
      ∃ a, forward M (shorter e.1 k) a = some (shorter e.2 k) := by
  intro s hs e he k hk
  simp only [deBruijnEdges, List.mem_map] at he
  obtain ⟨w, hw, rfl⟩ := he
  obtain ⟨hwlen, hws⟩ := mem_kmers hw
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  set a := w.getLast hwne with ha
  have hrow : (w.dropLast, a) ∈ M := by
    have := hrows s hs w hw
    simpa [kmerRow, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hwne] using this
  have ha_ne : a ≠ Symbol.sentinel := by
    intro h
    exact hsent s hs (h ▸ hws a (List.getLast_mem hwne))
  obtain ⟨t, ht, htw⟩ := htgt a ha_ne _ hrow rfl
  have hdl : w.dropLast ++ [a] = w := dropLast_append_getLast' hwne
  have htw' : t.1 = w.tail := by
    rw [htw, hdl, ← List.drop_one]
  refine ⟨a, ?_⟩
  -- the target and `shorter w.tail k` are suffixes of `w` of length `k`
  have hlenD : w.dropLast.length = K := by
    rw [List.length_dropLast, hwlen]
    omega
  have hx : (shorter w.dropLast k).length = k := by
    rw [shorter, length_rtake', hlenD]
    omega
  have heq : (shorter w.dropLast k ++ [a]).rtake (shorter w.dropLast k).length =
      shorter w.tail k := by
    have h1 : (shorter w.dropLast k ++ [a]).rtake (shorter w.dropLast k).length <:+ w := by
      refine (rtake_suffix' _ _).trans ?_
      obtain ⟨p, hp⟩ := rtake_suffix' w.dropLast k
      exact ⟨p, by rw [shorter, ← List.append_assoc, hp, hdl]⟩
    have h2 : shorter w.tail k <:+ w :=
      (rtake_suffix' _ _).trans (List.tail_suffix w)
    have hl : ((shorter w.dropLast k ++ [a]).rtake (shorter w.dropLast k).length).length =
        (shorter w.tail k).length := by
      have e1 : ((shorter w.dropLast k ++ [a]).rtake (shorter w.dropLast k).length).length = k := by
        rw [length_rtake', hx]
        simp only [List.length_append, List.length_singleton, hx]
        omega
      have e2 : (shorter w.tail k).length = k := by
        rw [shorter, length_rtake', List.length_tail, hwlen]
        omega
      rw [e1, e2]
    exact (List.suffix_of_suffix_length_le h1 h2 hl.le).eq_of_length hl
  have hc : HasEdge M (shorter w.dropLast k) a ∧
      IsNode M ((shorter w.dropLast k ++ [a]).rtake (shorter w.dropLast k).length) := by
    refine ⟨⟨_, hrow, rtake_suffix' _ _, rfl⟩, ⟨t, ht, ?_⟩⟩
    rw [heq, htw']
    exact rtake_suffix' _ _
  change forward M (shorter w.dropLast k) a = some (shorter w.tail k)
  unfold forward
  exact (ite_eq_left_iff.mpr fun h => absurd hc h).trans (congrArg some heq)

end Domains.Biology.ComputationalBiology.VariableOrderBOSS
