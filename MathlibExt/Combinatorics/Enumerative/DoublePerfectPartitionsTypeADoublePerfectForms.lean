/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
# Shapes of Type-A double-perfect partitions

For `r ≥ 1` and `N ≥ 2 * (r + 1)`, every Type-A double-perfect partition of `N`
of order `r` has one of two shapes: either it is `r + 1` ones together with
MacMahon's partition of an ordered factorization of `N - r` into factors at
least `2` that starts with `r + 1`, or it is MacMahon's partition of such a
factorization not starting with `r + 1`, together with one part `r + 1`. The
proof goes through MacMahon's bijection between perfect partitions and ordered
factorizations, proved here in the surjectivity direction.

## References

* Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
  Article A109, Corollary 2 with displays (14)-(17) (`integers-2025-A109-cor-2`).
-/

namespace MetaMathlibExt

@[expose] public section

-- If the first factor of a factorization is at least `2`, it is one more than the number of parts
-- `1` of its MacMahon partition.
theorem count_one_perfectPartitionOfFactorization (b : ℕ) (hb : 2 ≤ b)
    (bs : List ℕ) :
    (perfectPartitionOfFactorization (b :: bs)).count 1 = b - 1 := by
  simp only [perfectPartitionOfFactorization, Multiset.count_add,
    Multiset.count_replicate_self]
  have hnone : ((perfectPartitionOfFactorization bs).map (b * ·)).count 1 = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro hmem
    obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hmem
    rcases x with _ | x
    · simp at hx
    · have hle : 2 ≤ b * (x + 1) := by
        rw [mul_add, mul_one]
        exact le_add_left hb
      omega
  rw [hnone, add_zero]

-- If `a` divides the sum of `S` and every part of `S` other than `1`, and `S` has
-- fewer than `a` ones, then `S` has no ones.
private theorem count_one_eq_zero_of_dvd {a : ℕ} {S : Multiset ℕ}
    (hsum : a ∣ S.sum) (hdiv : ∀ y ∈ S, y ≠ 1 → a ∣ y)
    (hlt : S.count 1 < a) : S.count 1 = 0 := by
  have hsplit : S.filter (Eq 1) + S.filter (fun y => ¬ Eq 1 y) = S :=
    Multiset.filter_add_not (Eq 1) S
  have hones : S.filter (Eq 1) = Multiset.replicate (S.count 1) 1 :=
    Multiset.filter_eq S 1
  have hrest : a ∣ (S.filter (fun y => ¬ Eq 1 y)).sum := by
    apply Multiset.dvd_sum
    intro y hy
    obtain ⟨hyS, hyne⟩ := Multiset.mem_filter.mp hy
    exact hdiv y hyS (fun heq => hyne heq.symm)
  have hsum_eq : S.sum = S.count 1 + (S.filter (fun y => ¬ Eq 1 y)).sum := by
    conv_lhs => rw [← hsplit]
    rw [Multiset.sum_add, hones, Multiset.sum_replicate, Nat.nsmul_eq_mul, mul_one]
  rw [hsum_eq] at hsum
  have hdvd : a ∣ S.count 1 := (Nat.dvd_add_left hrest).mp hsum
  exact Nat.eq_zero_of_dvd_of_lt hdvd hlt

-- MacMahon's bijection, surjectivity direction: every perfect partition comes from
-- an ordered factorization into factors at least two.
private theorem exists_factorization_of_isPerfectPartition (n : ℕ) :
    ∀ {β : Multiset ℕ}, IsPerfectPartition n β →
      ∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ as.prod = n + 1 ∧
        perfectPartitionOfFactorization as = β := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β hβ
    have hpos : ∀ a ∈ β, 0 < a := hβ.1
    obtain ⟨hsum, huniq⟩ := isPerfectPartition_iff_existsUnique.mp hβ
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have hempty : β = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hx0 : x = 0 := Multiset.sum_eq_zero_iff.mp hsum x hx
        exact absurd hx0 (ne_of_gt (hpos x hx))
      refine ⟨[], fun a ha => by simp at ha, by simp, ?_⟩
      rw [hempty]
      rfl
    · -- The first factor is one more than the number of ones.
      have h1mem : 1 ∈ β := by
        obtain ⟨S, ⟨hSle, hSsum⟩, -⟩ := huniq 1 hn1
        have hSne : S ≠ 0 := by
          rintro rfl
          simp at hSsum
        obtain ⟨x, hxS⟩ := Multiset.exists_mem_of_ne_zero hSne
        have hxβ : x ∈ β := Multiset.mem_of_le hSle hxS
        have hle : x ≤ 1 := by
          rw [← hSsum]
          exact Multiset.le_sum_of_mem hxS
        have hx1 : x = 1 := by
          have hxpos := hpos x hxβ
          omega
        rwa [hx1] at hxβ
      have hc1 : 1 ≤ β.count 1 := Multiset.count_pos.mpr h1mem
      set a := β.count 1 + 1 with ha
      have ha2 : 2 ≤ a := by omega
      have ha_pos : 0 < a := by omega
      -- Every part is `1` or at least `a`.
      have hge : ∀ x ∈ β, x = 1 ∨ a ≤ x := by
        intro x hx
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · right
          by_contra hlt
          push Not at hlt
          have hxn : x ≤ n := by
            rw [← hsum]
            exact Multiset.le_sum_of_mem hx
          obtain ⟨S, -, hSuniq⟩ := huniq x hxn
          have hle_rep : Multiset.replicate x 1 ≤ β :=
            Multiset.le_count_iff_replicate_le.mp (by omega)
          have hmem2 :
              Multiset.replicate x 1 ≤ β ∧ (Multiset.replicate x 1).sum = x := by
            refine ⟨hle_rep, ?_⟩
            rw [Multiset.sum_replicate, Nat.nsmul_eq_mul, mul_one]
          have e1 :=
            hSuniq {x} ⟨Multiset.singleton_le.mpr hx, Multiset.sum_singleton x⟩
          have e2 := hSuniq (Multiset.replicate x 1) hmem2
          have heq : ({x} : Multiset ℕ) = Multiset.replicate x 1 := e1.trans e2.symm
          have hcount :
              Multiset.count x {x} = Multiset.count x (Multiset.replicate x 1) :=
            congrArg _ heq
          rw [Multiset.count_singleton, ite_eq_left rfl, Multiset.count_replicate,
            ite_eq_right (Ne.symm hx1)] at hcount
          omega
      -- Every part after the first is divisible by `a`.
      have key : ∀ x : ℕ, x ∈ β → 1 < x → a ∣ x := by
        intro x
        induction x using Nat.strong_induction_on with
        | _ x ihx =>
          intro hx h1x
          have hx1 : x ≠ 1 := by omega
          have hxa : a ≤ x := (hge x hx).resolve_left hx1
          set q := x / a with hq
          set t := x % a with ht
          have hxqt : a * q + t = x := Nat.div_add_mod x a
          have ht_lt : t < a := Nat.mod_lt x (by omega)
          rcases Nat.eq_zero_or_pos t with ht0 | ht1
          · have hmod : x % a = 0 := by
              rw [← ht, ht0]
            exact Nat.dvd_of_mod_eq_zero hmod
          · clear hq ht
            have hxn : x ≤ n := by
              rw [← hsum]
              exact Multiset.le_sum_of_mem hx
            have hq1 : 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with hq0 | hq0
              · rw [hq0] at hxqt
                simp at hxqt
                omega
              · exact hq0
            have haq_lt : a * q < x := by omega
            obtain ⟨S, ⟨hSle, hSsum⟩, -⟩ := huniq (a * q) (by omega)
            have hSmem : ∀ y ∈ S, y ≠ 1 → a ∣ y := by
              intro y hy hy1
              have hyβ : y ∈ β := Multiset.mem_of_le hSle hy
              have h1y : 1 < y := by
                have h0 := hpos y hyβ
                omega
              have hylt : y < x := by
                have hle : y ≤ a * q := by
                  rw [← hSsum]
                  exact Multiset.le_sum_of_mem hy
                omega
              exact ihx y hylt hyβ h1y
            have hScount_le : S.count 1 ≤ β.count 1 :=
              Multiset.count_le_of_le 1 hSle
            have hSdvd : a ∣ S.sum := by
              rw [hSsum]
              exact dvd_mul_right a q
            have hScount0 : S.count 1 = 0 :=
              count_one_eq_zero_of_dvd hSdvd hSmem (by omega)
            have hSub : S + Multiset.replicate t 1 ≤ β := by
              rw [Multiset.le_iff_count]
              intro y
              rw [Multiset.count_add]
              by_cases hy1 : y = 1
              · subst hy1
                rw [hScount0, Multiset.count_replicate_self, Nat.zero_add]
                omega
              · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hy1),
                  Nat.add_zero]
                exact Multiset.count_le_of_le y hSle
            have hSsum2 : (S + Multiset.replicate t 1).sum = x := by
              rw [Multiset.sum_add, hSsum, Multiset.sum_replicate, Nat.nsmul_eq_mul,
                mul_one]
              exact hxqt
            obtain ⟨S₀, -, hS₀uniq⟩ := huniq x hxn
            have e1 :=
              hS₀uniq {x} ⟨Multiset.singleton_le.mpr hx, Multiset.sum_singleton x⟩
            have e2 := hS₀uniq (S + Multiset.replicate t 1) ⟨hSub, hSsum2⟩
            have heq : ({x} : Multiset ℕ) = S + Multiset.replicate t 1 :=
              e1.trans e2.symm
            have hcount :
                Multiset.count 1 {x} =
                  Multiset.count 1 (S + Multiset.replicate t 1) :=
              congrArg _ heq
            rw [Multiset.count_singleton, ite_eq_right (by omega : ¬ (1 : ℕ) = x),
              Multiset.count_add, hScount0, Multiset.count_replicate_self,
              Nat.zero_add] at hcount
            omega
      -- The non-one parts, divided by `a`, form a smaller perfect partition.
      set β' := β - Multiset.replicate (β.count 1) 1 with hβ'def
      have hrep_le : Multiset.replicate (β.count 1) 1 ≤ β :=
        Multiset.le_count_iff_replicate_le.mp (le_refl _)
      have hsplit : Multiset.replicate (β.count 1) 1 + β' = β :=
        add_tsub_cancel_of_le hrep_le
      have hdiv' : ∀ y ∈ β', a ∣ y := by
        intro y hy
        have hmem : y ∈ β - Multiset.replicate (β.count 1) 1 := hy
        have hyβ : y ∈ β := Multiset.mem_of_le (Multiset.sub_le_self β _) hmem
        have hy1 : y ≠ 1 := by
          intro heq
          subst heq
          have hcount :=
            Multiset.count_sub (1 : ℕ) β (Multiset.replicate (β.count 1) 1)
          rw [Multiset.count_replicate_self, Nat.sub_self] at hcount
          have hpos1 := Multiset.count_pos.mpr hmem
          omega
        have h1y : 1 < y := by
          have h0 := hpos y hyβ
          omega
        exact key y hyβ h1y
      set δ := β'.map (· / a) with hδdef
      have hmap_up : δ.map (a * ·) = β' := by
        have hcongr : δ.map (a * ·) = β'.map (fun x => x) := by
          rw [hδdef, Multiset.map_map]
          apply Multiset.map_congr rfl
          intro y hy
          change a * (y / a) = y
          exact Nat.mul_div_cancel' (hdiv' y hy)
        rwa [Multiset.map_id'] at hcongr
      have hsum_map : β'.sum = a * δ.sum := by
        have h := congrArg Multiset.sum hmap_up
        rw [Multiset.sum_map_mul_left, Multiset.map_id'] at h
        exact h.symm
      have hcc : β.sum = β.count 1 + β'.sum := by
        have h := congrArg Multiset.sum hsplit
        rw [Multiset.sum_add, Multiset.sum_replicate, Nat.nsmul_eq_mul, mul_one] at h
        omega
      have htotal : n + 1 = a * (δ.sum + 1) := by
        calc n + 1 = β.count 1 + 1 + β'.sum := by omega
          _ = a + a * δ.sum := by omega
          _ = a * (δ.sum + 1) := by rw [mul_add, mul_one, add_comm]
      have hdiv_an1 : a ∣ n + 1 := ⟨δ.sum + 1, htotal⟩
      have hdiv_eq : (n + 1) / a = δ.sum + 1 := by
        rw [htotal, mul_comm, Nat.mul_div_cancel _ ha_pos]
      have hδsum : δ.sum = (n + 1) / a - 1 := by omega
      have hδpos : ∀ y ∈ δ, 0 < y := by
        intro y hy
        obtain ⟨z, hzβ', rfl⟩ := Multiset.mem_map.mp hy
        have hdivz := hdiv' z hzβ'
        have hzβ : z ∈ β := by
          rw [hβ'def] at hzβ'
          exact Multiset.mem_of_le (Multiset.sub_le_self β _) hzβ'
        have hzpos := hpos z hzβ
        have hza : a ≤ z := Nat.le_of_dvd hzpos hdivz
        exact Nat.div_pos hza ha_pos
      have hδ : IsPerfectPartition ((n + 1) / a - 1) δ := by
        rw [isPerfectPartition_iff_existsUnique]
        refine ⟨hδsum, fun k hk => ?_⟩
        have hkδ : k ≤ δ.sum := by omega
        rcases Nat.eq_zero_or_pos k with rfl | hk1
        · refine ⟨0, ⟨Multiset.zero_le δ, by simp⟩, fun T hT => ?_⟩
          obtain ⟨hTle, hTsum⟩ := hT
          by_contra hne
          obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
          have hyδ : y ∈ δ := Multiset.mem_of_le hTle hy
          have hy0 : y = 0 := Multiset.sum_eq_zero_iff.mp hTsum y hy
          have hypos := hδpos y hyδ
          omega
        · have hakn : a * k ≤ n := by
            have h1 : a * k ≤ a * δ.sum := Nat.mul_le_mul (le_refl a) hkδ
            omega
          obtain ⟨S, ⟨hSle, hSsum⟩, hSuniq⟩ := huniq (a * k) hakn
          have hSmem : ∀ y ∈ S, y ≠ 1 → a ∣ y := by
            intro y hy hy1
            have hyβ : y ∈ β := Multiset.mem_of_le hSle hy
            have h1y : 1 < y := by
              have h0 := hpos y hyβ
              omega
            exact key y hyβ h1y
          have hScount_le : S.count 1 ≤ β.count 1 :=
            Multiset.count_le_of_le 1 hSle
          have hSdvd : a ∣ S.sum := by
            rw [hSsum]
            exact dvd_mul_right a k
          have hScount0 : S.count 1 = 0 :=
            count_one_eq_zero_of_dvd hSdvd hSmem (by omega)
          have hSne1 : ∀ y ∈ S, y ≠ 1 := by
            intro y hy heq
            subst heq
            have hpos1 := Multiset.count_pos.mpr hy
            omega
          have hSle' : S ≤ β' := by
            rw [hβ'def, Multiset.le_iff_count]
            intro y
            rw [Multiset.count_sub]
            by_cases hy1 : y = 1
            · subst hy1
              rw [hScount0]
              exact Nat.zero_le _
            · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hy1),
                Nat.sub_zero]
              exact Multiset.count_le_of_le y hSle
          have hmapS : (S.map (· / a)).map (a * ·) = S := by
            have hcongr : (S.map (· / a)).map (a * ·) = S.map (fun x => x) := by
              rw [Multiset.map_map]
              apply Multiset.map_congr rfl
              intro y hy
              change a * (y / a) = y
              exact Nat.mul_div_cancel' (hSmem y hy (hSne1 y hy))
            rwa [Multiset.map_id'] at hcongr
          have hTsum : (S.map (· / a)).sum = k := by
            have h := congrArg Multiset.sum hmapS
            rw [Multiset.sum_map_mul_left, Multiset.map_id', hSsum] at h
            exact Nat.mul_left_cancel ha_pos h
          refine ⟨S.map (· / a), ⟨Multiset.map_le_map hSle', hTsum⟩, fun T' hT' => ?_⟩
          obtain ⟨hT'le, hT'sum⟩ := hT'
          have hinj : Function.Injective (a * ·) := by
            intro u v huv
            change a * u = a * v at huv
            exact Nat.mul_left_cancel ha_pos huv
          apply Multiset.map_injective hinj
          have hle_T : T'.map (a * ·) ≤ β := by
            have hle1 : T'.map (a * ·) ≤ δ.map (a * ·) := Multiset.map_le_map hT'le
            rw [hmap_up] at hle1
            have hle2 : β' ≤ β := by
              rw [hβ'def]
              exact Multiset.sub_le_self β _
            exact hle1.trans hle2
          have hsum_T : (T'.map (a * ·)).sum = a * k := by
            rw [Multiset.sum_map_mul_left, Multiset.map_id', hT'sum]
          have h1 : T'.map (a * ·) = S := hSuniq _ ⟨hle_T, hsum_T⟩
          have h2 : (S.map (· / a)).map (a * ·) = S := hmapS
          rw [h1, h2]
      have hmlt : (n + 1) / a - 1 < n := by
        have hlt : (n + 1) / a < n + 1 := Nat.div_lt_self (by omega) (by omega)
        omega
      obtain ⟨as, has2, hasprod, hasP⟩ := ih _ hmlt hδ
      refine ⟨a :: as, ?_, ?_, ?_⟩
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ha2
        · exact has2 b hb
      · have hprod : as.prod = (n + 1) / a := by omega
        rw [List.prod_cons, hprod]
        exact Nat.mul_div_cancel' hdiv_an1
      · simp only [perfectPartitionOfFactorization]
        rw [hasP, hmap_up, show a - 1 = β.count 1 by omega]
        exact hsplit

/-- **Shapes of Type-A double-perfect partitions.** Let $r \ge 1$ and $N \ge 2(r+1)$. For a
finite sequence $(a_1, \dots, a_k)$ write
$P(a_1, \dots, a_k) = (1^{a_1-1}, a_1^{a_2-1}, \dots, (a_1\cdots a_{k-1})^{a_k-1})$ for the
partition that MacMahon's bijection attaches to the ordered factorization $a_1 \cdots a_k$,
where $x^e$ denotes $e$ parts equal to $x$, and let $\cup$ join parts with multiplicity. Every
Type-A double-perfect partition $\lambda$ of $N$ of order $r$ has one of two shapes. Either
there are $k \ge 1$ and integers $a_2, \dots, a_k \ge 2$ with $(r+1) a_2 \cdots a_k = N - r$ and
$\lambda = (1^{r+1}) \cup P(r+1, a_2, \dots, a_k) =
(1^{2r+1}, (r+1)^{a_2-1}, ((r+1)a_2)^{a_3-1}, \dots)$; or there are $k \ge 0$ and integers
$a_1, \dots, a_k \ge 2$ with $a_1 \cdots a_k = N - r$, with $a_1 \ne r + 1$ if $k \ge 1$, and
$\lambda = P(a_1, \dots, a_k) \cup (r+1)$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Corollary 2 with displays (14)-(17) (`integers-2025-A109-cor-2`). -/
public theorem typeADoublePerfect_forms (r N : ℕ) (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N)
    (l : Multiset ℕ) (hl : IsTypeADoublePerfect r N l) :
    (∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ (r + 1) * as.prod = N - r ∧
      l = Multiset.replicate (r + 1) 1 + perfectPartitionOfFactorization ((r + 1) :: as)) ∨
    (∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ as.prod = N - r ∧ as.head? ≠ some (r + 1) ∧
      l = perfectPartitionOfFactorization as + {r + 1})
    := by
  obtain ⟨β, hβ, hcase⟩ := (isTypeADoublePerfect_iff r N hr hN l).mp hl
  have hNr : N - r - 1 + 1 = N - r := by omega
  rcases hcase with ⟨hc, rfl⟩ | ⟨hcne, -, rfl⟩
  · obtain ⟨bs, hbs2, hbsprod, hbsP⟩ :=
      exists_factorization_of_isPerfectPartition (N - r - 1) hβ
    rw [hNr] at hbsprod
    rcases bs with _ | ⟨b, bs'⟩
    · simp [List.prod_nil] at hbsprod
      omega
    · have hb2 : 2 ≤ b := hbs2 b (by simp)
      have hcount := count_one_perfectPartitionOfFactorization b hb2 bs'
      rw [hbsP] at hcount
      have hb : b = r + 1 := by omega
      subst hb
      refine Or.inl ⟨bs', fun a ha => hbs2 a (by simp [ha]), ?_, ?_⟩
      · rw [List.prod_cons] at hbsprod
        exact hbsprod
      · rw [← hbsP, add_comm]
  · obtain ⟨bs, hbs2, hbsprod, hbsP⟩ :=
      exists_factorization_of_isPerfectPartition (N - r - 1) hβ
    rw [hNr] at hbsprod
    refine Or.inr ⟨bs, hbs2, hbsprod, ?_, ?_⟩
    · cases bs with
      | nil => simp
      | cons b bs' =>
        simp only [List.head?_cons]
        intro hcon
        have hb2 : 2 ≤ b := hbs2 b (by simp)
        have hcount := count_one_perfectPartitionOfFactorization b hb2 bs'
        rw [hbsP] at hcount
        simp at hcon
        omega
    · rw [← hbsP]

end

end MetaMathlibExt
