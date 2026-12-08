/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial

/-!
# Locally integer polynomial functions on a union of sets

For a family `V : ι → Set ℤ` and `f : ℤ → ℤ`, the restriction to `⋃ i, V i` is locally
integer polynomial exactly when each restriction to `V i` is. The hypothesis requires that,
for every `i, j` (including `i = j`) and distinct `a ∈ V i`, `b ∈ V j`, the intersection
`V i ∩ V j` contains infinitely many points `a + (b - a) * n`, with `n : ℤ`.
The proof constructs compatible integer interpolants using products of vanishing factors.

## References

* Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
  Article A41, Theorem 9 (`integers-2025-A41-thm-9`).
-/

open Polynomial

namespace MetaMathlibExt

private theorem prod_sup_le {R α : Type*} [CommRing R] (s : Finset α)
    (I : α → Ideal R) (J : Ideal R) :
    (∏ i ∈ s, (I i ⊔ J)) ≤ (∏ i ∈ s, I i) ⊔ J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    calc
      (I a ⊔ J) * (∏ i ∈ s, (I i ⊔ J)) ≤
          (I a ⊔ J) * ((∏ i ∈ s, I i) ⊔ J) := Ideal.mul_mono le_rfl ih
      _ ≤ I a * (∏ i ∈ s, I i) ⊔ J := by
        rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
        exact sup_le (sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right))
          (sup_le (Ideal.mul_le_right.trans le_sup_right)
            (Ideal.mul_le_right.trans le_sup_right))

private theorem distinct_choices {α : Type*} (s : Finset α) (A : α → Set ℤ)
    (hA : ∀ a ∈ s, (A a).Infinite) :
    ∃ w : α → ℤ, Set.InjOn w s ∧ ∀ a ∈ s, w a ∈ A a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨w, hw, hmem⟩ := ih (fun b hb => hA b (Finset.mem_insert_of_mem hb))
    obtain ⟨z, hz, hzw⟩ := (hA a (Finset.mem_insert_self _ _)).exists_notMem_finite
      (s.image w).finite_toSet
    refine ⟨Function.update w a z, ?_, ?_⟩
    · intro b hb c hc heq
      by_cases hba : b = a
      · subst b
        by_cases hca : c = a
        · exact hca.symm
        · simp only [Function.update_self, Function.update_of_ne hca] at heq
          exact (hzw (Finset.mem_image.mpr ⟨c, (Finset.mem_insert.mp hc).resolve_left hca,
            heq.symm⟩)).elim
      · by_cases hca : c = a
        · subst c
          simp only [Function.update_self, Function.update_of_ne hba] at heq
          exact (hzw (Finset.mem_image.mpr ⟨b, (Finset.mem_insert.mp hb).resolve_left hba,
            heq⟩)).elim
        · simp only [Function.update_of_ne hba, Function.update_of_ne hca] at heq
          exact hw ((Finset.mem_insert.mp hb).resolve_left hba)
            ((Finset.mem_insert.mp hc).resolve_left hca) heq
    · intro b hb
      by_cases hba : b = a
      · subst b
        simpa using hz
      · simpa only [Function.update_of_ne hba] using
          hmem b ((Finset.mem_insert.mp hb).resolve_left hba)

private theorem pair_prod_sup_le {R α β : Type*} [CommRing R]
    (s : Finset α) (t : Finset β) (I : α → Ideal R) (J : β → Ideal R) :
    (∏ a ∈ s, ∏ b ∈ t, (I a ⊔ J b)) ≤
      (∏ a ∈ s, I a) ⊔ (∏ b ∈ t, J b) := by
  calc
    (∏ a ∈ s, ∏ b ∈ t, (I a ⊔ J b)) ≤
        ∏ a ∈ s, (I a ⊔ ∏ b ∈ t, J b) := by
      apply Finset.prod_le_prod
      intro a ha
      simpa only [sup_comm] using prod_sup_le t J (I a)
    _ ≤ (∏ a ∈ s, I a) ⊔ (∏ b ∈ t, J b) := prod_sup_le s I _

private theorem vanishing_prod_dvd (s : Finset ℤ) (p : ℤ[X])
    (h : ∀ x ∈ s, p.eval x = 0) : (∏ x ∈ s, (X - C x)) ∣ p := by
  by_cases hp : p = 0
  · simp [hp]
  change (s.val.map fun x => X - C x).prod ∣ p
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hp s.val).mpr
  exact (Multiset.le_iff_subset s.nodup).mpr (fun x hx => (Polynomial.mem_roots hp).mpr (h x hx))

@[expose] public section

/-- **Locally integer polynomial functions on a union of sets.** For $S \subseteq \mathbb{Z}$, write
$\mathrm{LIP}(S)$ for the ring of locally integer polynomial functions $S \to \mathbb{Z}$. Let
$(V_i)_{i \in I}$ be a family of subsets of $\mathbb{Z}$ with union $U = \bigcup_{i \in I} V_i$.
Suppose that for all $i, j \in I$, not necessarily distinct, and all $a_1 \in V_i$ and
$a_2 \in V_j$ with $a_1 \ne a_2$, the set $V_i \cap V_j$ contains infinitely many elements of
$\{a_1 + (a_2 - a_1) n : n \in \mathbb{Z}\}$. Then for every $f : \mathbb{Z} \to \mathbb{Z}$, the
restriction of $f$ to $U$ lies in $\mathrm{LIP}(U)$ if and only if, for every $i \in I$, the
restriction of $f$ to $V_i$ lies in $\mathrm{LIP}(V_i)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 9 (`integers-2025-A41-thm-9`). -/
public theorem lip_iUnion_iff {ι : Type*} (V : ι → Set ℤ) (f : ℤ → ℤ)
    (hV : ∀ i j, ∀ a₁ ∈ V i, ∀ a₂ ∈ V j, a₁ ≠ a₂ →
      (V i ∩ V j ∩ {x | ∃ n : ℤ, x = a₁ + (a₂ - a₁) * n}).Infinite) :
    (⋃ i, V i).domRestrict f ∈ lipSubring (⋃ i, V i) ↔
      ∀ i, (V i).domRestrict f ∈ lipSubring (V i)
    := by
  classical
  constructor
  · intro hf i
    rw [mem_lipSubring_iff]
    intro T
    let inclusion (x : V i) : (⋃ j, V j) := ⟨x, Set.mem_iUnion.mpr ⟨i, x.property⟩⟩
    obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf (T.image inclusion)
    exact ⟨p, fun x hx => hp (inclusion x) (Finset.mem_image_of_mem inclusion hx)⟩
  · intro hf
    have finite (J : Finset ι) : ∀ S : Finset ℤ,
        (S : Set ℤ) ⊆ ⋃ j ∈ J, V j → ∃ p : ℤ[X], ∀ x ∈ S, p.eval x = f x := by
      induction J using Finset.induction_on with
      | empty =>
        intro S hS
        refine ⟨0, fun x hx => ?_⟩
        simpa using hS hx
      | @insert i J hi ih =>
        intro S hS
        let U := ⋃ j ∈ J, V j
        let A := S.filter (· ∈ U)
        let B := S.filter (· ∉ U)
        have hSU : (S : Set ℤ) ⊆ U ∪ V i := by
          intro x hx
          obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (hS hx)
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inr hxj
          · exact Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj, hxj⟩)
        have hA : (A : Set ℤ) ⊆ U := fun x hx => (Finset.mem_filter.mp hx).2
        have hB : (B : Set ℤ) ⊆ V i := fun x hx =>
          (hSU (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2
        let common (z : ℤ × ℤ) := U ∩ V i ∩
          {x | ∃ n : ℤ, x = z.1 + (z.2 - z.1) * n}
        have hC : ∀ z ∈ A ×ˢ B, (common z).Infinite := by
          intro z hz
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
          obtain ⟨j, hj, haj⟩ := Set.mem_iUnion₂.mp (hA ha)
          have hab : z.1 ≠ z.2 := fun h => (Finset.mem_filter.mp hb).2 (h ▸ hA ha)
          apply (hV j i z.1 haj z.2 (hB hb) hab).mono
          intro x hx
          exact ⟨⟨Set.mem_iUnion₂.mpr ⟨j, hj, hx.1.1⟩, hx.1.2⟩, hx.2⟩
        obtain ⟨w, hw, hwC⟩ := distinct_choices (A ×ˢ B) common hC
        let W := (A ×ˢ B).image w
        have hWU : (W : Set ℤ) ⊆ U := by
          rintro x hx
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
          exact (hwC z hz).1.1
        have hWi : (W : Set ℤ) ⊆ V i := by
          rintro x hx
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
          exact (hwC z hz).1.2
        obtain ⟨p, hp⟩ := ih (A ∪ W) (by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact hA hx
          · exact hWU hx)
        let T := (B ∪ W).subtype (· ∈ V i)
        obtain ⟨q, hqT⟩ := mem_lipSubring_iff.mp (hf i) T
        have hq : ∀ x ∈ B ∪ W, q.eval x = f x := by
          intro x hx
          have hxi : x ∈ V i := by
            rcases Finset.mem_union.mp hx with hx | hx
            · exact hB hx
            · exact hWi hx
          exact hqT ⟨x, hxi⟩ (Finset.mem_subtype.mpr hx)
        let I (a : ℤ) : Ideal ℤ[X] := Ideal.span {X - C a}
        have hfactor : ∀ a ∈ A, ∀ b ∈ B,
            Ideal.span {X - C (w (a, b))} ≤ I a ⊔ I b := by
          intro a ha b hb
          obtain ⟨n, hn⟩ := (hwC (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)).2
          apply Ideal.span_le.mpr
          intro r hr
          obtain rfl := Set.mem_singleton_iff.mp hr
          apply Submodule.mem_sup.mpr
          refine ⟨C (1 - n) * (X - C a), ?_, C n * (X - C b), ?_, ?_⟩
          · exact (I a).mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
          · exact (I b).mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
          · rw [hn]
            simp only [C_add, C_sub, C_mul, C_1]
            ring
        have hprod : Ideal.span {∏ z ∈ A ×ˢ B, (X - C (w z))} ≤
            Ideal.span {∏ a ∈ A, (X - C a)} ⊔ Ideal.span {∏ b ∈ B, (X - C b)} := by
          rw [← Ideal.prod_span_singleton, Finset.prod_product]
          calc
            (∏ a ∈ A, ∏ b ∈ B, Ideal.span {X - C (w (a, b))}) ≤
                ∏ a ∈ A, ∏ b ∈ B, (I a ⊔ I b) := by
              apply Finset.prod_le_prod
              intro a ha
              exact Finset.prod_le_prod (hfactor a ha)
            _ ≤ (∏ a ∈ A, I a) ⊔ (∏ b ∈ B, I b) := pair_prod_sup_le A B I I
            _ = _ := by simp only [I, Ideal.prod_span_singleton]
        have hdiv : (∏ z ∈ A ×ˢ B, (X - C (w z))) ∣ p - q := by
          have hd := vanishing_prod_dvd W (p - q) (fun x hx => by
            rw [eval_sub, hp x (Finset.mem_union_right _ hx),
              hq x (Finset.mem_union_right _ hx), sub_self])
          simpa only [W, Finset.prod_image hw] using hd
        obtain ⟨u, hu, v, hv, huv⟩ :=
          Submodule.mem_sup.mp (hprod (Ideal.mem_span_singleton.mpr hdiv))
        refine ⟨p - u, fun x hx => ?_⟩
        by_cases hxU : x ∈ U
        · have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hx, hxU⟩
          have hzero : u.eval x = 0 := by
            obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
            rw [eval_mul, eval_prod]
            simp [Finset.prod_eq_zero hxA (sub_self x)]
          rw [eval_sub, hzero, sub_zero]
          exact hp x (Finset.mem_union_left _ hxA)
        · have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx, hxU⟩
          have hzero : v.eval x = 0 := by
            obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hv
            rw [eval_mul, eval_prod]
            simp [Finset.prod_eq_zero hxB (sub_self x)]
          have heq : p - u = q + v := by linear_combination -huv
          rw [heq, eval_add, hzero, add_zero]
          exact hq x (Finset.mem_union_left _ hxB)
    rw [mem_lipSubring_iff]
    intro T
    let color (x : (⋃ i, V i)) := Classical.choose (Set.mem_iUnion.mp x.property)
    let J := T.image color
    let S := T.map (Function.Embedding.subtype (· ∈ ⋃ i, V i))
    obtain ⟨p, hp⟩ := finite J S (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact Set.mem_iUnion₂.mpr ⟨color y, Finset.mem_image_of_mem color hy,
        Classical.choose_spec (Set.mem_iUnion.mp y.property)⟩)
    exact ⟨p, fun x hx => hp x (Finset.mem_map_of_mem _ hx)⟩

end

end MetaMathlibExt
