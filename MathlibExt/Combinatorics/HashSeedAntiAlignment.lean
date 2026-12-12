/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Least diagonal count with fixed seed histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and dictionary collisions, pp. 64, 66–67. Vadhan defines finite hash
families and discusses pair collisions. The fixed-histogram seed permutation optimum is proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.HashSeedAntiAlignment
open Finset Equiv
variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-- **Collision count after relabeling one key's seeds.** The two finite tables
record addresses for two distinct keys. Permuting the second table preserves both
single-key output histograms. Count seed slots on which the two addresses coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and dictionary collisions, pp. 64, 66–67. Vadhan defines a hash
family as a distribution over address functions. This optimization fixes two individual address
histograms. -/
def collisions (x y : I → B) (s : Perm I) := #{i | x i=y (s i)}

/-- **Swap-optimal seed alignment is globally optimal.** For finite seed and bucket
alphabets, let $L_b,R_b$ count the occurrences of bucket $b$ in the two tables. The least
collision count over permutations is $\max_b(L_b+R_b-N)_+$ for $N$ seed slots. Every
permutation without a strictly improving two-slot swap already achieves that value. If
it has any collision, one bucket must occupy at least one side of every slot. The claim
concerns one pair of keys; it does not optimize all keys in a hash family simultaneously.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and dictionary collisions, pp. 64, 66–67. Vadhan studies collision
probabilities for static hashing. The fixed-histogram optimum and the local swap certificate are
proved here. -/
theorem minimum (x y : I → B) :
    let L := fun b ↦ univ.filter (fun i ↦ x i=b); let R := fun b ↦ univ.filter (fun i ↦ y i=b)
    let opt := univ.sup (fun b ↦ (L b).card+(R b).card-Fintype.card I)
    (∃ s : Perm I,collisions x y s=opt) ∧ ∀ s : Perm I,
      ((∀ i j,collisions x y s≤collisions x y ((Equiv.swap i j).trans s)) ↔ collisions x y s=opt) ∧
      ((∀ u : Perm I,collisions x y s≤collisions x y u) ↔ collisions x y s=opt) := by
  classical
  intro L R opt
  let hits := fun s : Perm I ↦ univ.filter (fun i ↦ x i=y (s i))
  let right := fun (s : Perm I) b ↦ univ.filter (fun i ↦ y (s i)=b)
  have rc (s : Perm I) b : (right s b).card=(R b).card := by
    have eq : right s b=(R b).map s.symm.toEmbedding := by ext i; simp [right,R]
    rw [eq,card_map]
  have lb (s : Perm I) : opt≤collisions x y s := by
    apply Finset.sup_le; intro b _; have inc : L b ∩ right s b ⊆ hits s := by
      intro i h; obtain ⟨l,r⟩ := mem_inter.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp l).2.trans (mem_filter.mp r).2.symm⟩
    have e := card_union_add_card_inter (L b) (right s b); rw [rc] at e
    have z := card_le_card inc; have cap := card_le_univ (L b ∪ right s b)
    change _≤(hits s).card; omega
  let localOk := fun s : Perm I ↦ ∀ i j,collisions x y s≤collisions x y ((Equiv.swap i j).trans s)
  have cert (s : Perm I) (ok : localOk s) : collisions x y s=opt := by
    apply le_antisymm _ (lb _)
    by_cases some : (hits s).Nonempty
    · obtain ⟨i,hi⟩ := some; let b := x i; have bi : y (s i)=b := (mem_filter.mp hi).2.symm
      have all j : j ∈ L b ∨ j ∈ right s b := by
        by_contra! no; have xj : x j≠b := fun e ↦ no.1 (mem_filter.mpr ⟨mem_univ _,e⟩)
        have yj : y (s j)≠b := fun e ↦ no.2 (mem_filter.mpr ⟨mem_univ _,e⟩)
        have ne : i≠j := by rintro rfl; exact xj rfl
        let u := (Equiv.swap i j).trans s
        have sub : hits u ⊆ (hits s).erase i := by
          intro z hz; have eql := (mem_filter.mp hz).2
          by_cases ai : z=i
          · subst z; simp [u] at eql; exact (yj eql.symm).elim
          · by_cases aj : z=j
            · subst z; simp [u] at eql; exact (xj (eql.trans bi)).elim
            · refine mem_erase.mpr ⟨ai,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
              simpa [u,Equiv.swap_apply_of_ne_of_ne ai aj] using eql
        have cut := (card_le_card sub).trans_lt (card_erase_lt_of_mem hi)
        exact (not_lt_of_ge (ok i j)) cut
      have cov : L b ∪ right s b=univ := by
        ext j; simp only [mem_union,mem_univ,iff_true]; exact all j
      have intersection : hits s=L b ∩ right s b := by
        ext j; simp only [hits,L,right,mem_filter,mem_inter,mem_univ,true_and]
        have side := all j; simp only [L,right,mem_filter,mem_univ,true_and] at side; grind
      have e := card_union_add_card_inter (L b) (right s b)
      rw [cov,card_univ,rc,← intersection] at e
      have h := Finset.le_sup (f := fun b ↦ (L b).card+(R b).card-Fintype.card I) (mem_univ b)
      change (hits s).card≤opt; change _≤opt at h; omega
    · change (hits s).card ≤ opt; simp [not_nonempty_iff_eq_empty.mp some]
  obtain ⟨v,_,best⟩ := exists_min_image (univ : Finset (Perm I)) (collisions x y) ⟨1,mem_univ _⟩
  refine ⟨⟨v,cert v (fun i j ↦ best _ (mem_univ _))⟩,?_⟩
  intro s; refine ⟨⟨cert s,fun eq i j ↦ eq ▸ lb _⟩,
    ⟨fun global ↦ cert s (fun i j ↦ global _),fun eq u ↦ eq ▸ lb u⟩⟩

end MathlibExt.Combinatorics.HashSeedAntiAlignment
