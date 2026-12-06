/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfMaxBlockScaling
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Basic

/-!
# Unit reductions in the Zeckendorf closure

For a list of length at least two with nonzero first entry, a member of the closure that is
not a finitely supported member of the periodic collection admits unit reductions at arbitrarily
large indices. In an infinite sum of proper blocks, lower the last nonzero digit of a block and
shorten its interval. In a maximal tail, lower the last nonzero digit of a period and restart
the maximal tail at the next period.

## References

* Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
  pp. 1–45, Definition 22 and Lemma 14 (§4.1.2, pp. 28–29).
  <https://math.colgate.edu/~integers/z25/z25.pdf>
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The closure $\bar E^*$ of $E^*$.** Let $L$ be a list of natural numbers, $E^*$ the collection
determined by $L$, and index coefficient functions from $1$. The collection $\bar E^*$ consists
of the elements of $E^*$ together with every function $\varepsilon : \mathbb N \to \mathbb N$ for
which there is an index $b \ge 0$ such that the function agreeing with $\varepsilon$ at the
indices $\le b$ and vanishing elsewhere is a sum of disjoint proper $L^*$-blocks with support
intervals inside $[1, b]$, and $\varepsilon_i = \bar\beta^{b+1}_i$ for all $i \ge b + 1$, where
$\bar\beta^{b+1}$ is the maximal $L^*$-block starting at index $b + 1$. These extra functions
have the form $\sum_m \zeta^m + \bar\beta^{b+1}$ with proper $L^*$-blocks $\zeta^m$; the case
$b = 0$ gives $\bar\beta^1$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 22. -/
public def lStarClosure (L : List ℕ) : Set (ℕ → ℕ) :=
  lStarCollection L ∪ {ε | ∃ b I, IsLStarBlockSum L I (fun i => if i < b then ε i else 0) ∧
    (∀ p ∈ I, p.2 < b) ∧ ∀ i, b ≤ i → ε i = maxLStarBlock L b i}

/-- **Membership in the Zeckendorf closure.** A coefficient function lies in the $L^*$-closure
if and only if it is a nonzero sum of disjoint proper blocks, or some index `b` splits it into
a sum of disjoint proper blocks below `b` (possibly zero), with every interval ending below `b`,
and the maximal block starting at `b` from that index onward. -/
public theorem mem_lStarClosure_iff {L : List ℕ} {ε : ℕ → ℕ} :
    ε ∈ lStarClosure L ↔
      (ε ≠ 0 ∧ ∃ I, IsLStarBlockSum L I ε) ∨
      ∃ b I, IsLStarBlockSum L I (fun i => if i < b then ε i else 0) ∧
        (∀ p ∈ I, p.2 < b) ∧ ∀ i, b ≤ i → ε i = maxLStarBlock L b i :=
  Iff.rfl

end

private theorem exists_reduction_in_collection {L : List ℕ} {ε : ℕ → ℕ} {I : Set (ℕ × ℕ)}
    (hI : IsLStarBlockSum L I ε) (hunbounded : ∀ M, ∃ i, M < i ∧ ε i ≠ 0) (M : ℕ) :
    ∃ r, M < r ∧ 1 ≤ ε r ∧ Function.update ε r (ε r - 1) ≠ 0 ∧
      ∃ J, IsLStarBlockSum L J (Function.update ε r (ε r - 1)) := by
  classical
  obtain ⟨hdisj, hdigit, hsupp⟩ := isLStarBlockSum_iff.mp hI
  obtain ⟨i, hMi, hi⟩ := hunbounded M
  have hiCov := hsupp hi
  simp only [Set.mem_iUnion, exists_prop] at hiCov
  obtain ⟨p, hp, hip⟩ := hiCov
  let r := Nat.findGreatest (fun j => ε j ≠ 0) p.2
  have hir : i ≤ r := Nat.le_findGreatest hip.2 hi
  have hrs : p.1 ≤ r := hip.1.trans hir
  have hrk : r ≤ p.2 := Nat.findGreatest_le _
  have hr : ε r ≠ 0 := Nat.findGreatest_spec (P := fun j => ε j ≠ 0) hip.2 hi
  have hrp : r ∈ Set.Icc p.1 p.2 := ⟨hrs, hrk⟩
  let υ := Function.update ε r (ε r - 1)
  let J := I \ {p}
  have hsep {q : ℕ × ℕ} (hq : q ∈ J) : Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2) :=
    hdisj hp hq.1 (Ne.symm (by simpa using hq.2 : q ≠ p))
  have hold {q : ℕ × ℕ} (hq : q ∈ J) {j : ℕ} (hj : j ∈ Set.Icc q.1 q.2) : υ j = ε j := by
    have hjr : j ≠ r := by
      rintro rfl
      exact Set.disjoint_left.mp (hsep hq) hrp hj
    exact Function.update_of_ne hjr ..
  refine ⟨r, hMi.trans_le hir, Nat.one_le_iff_ne_zero.mpr hr, ?_,
    insert (p.1, r) J, isLStarBlockSum_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨j, hrj, hj⟩ := hunbounded r
    intro hzero
    apply hj
    simpa only [υ, Function.update_of_ne hrj.ne', Pi.zero_apply] using congrFun hzero j
  · exact (hdisj.subset (show J ⊆ I from fun _ h => h.1)).insert fun q hq _ =>
      (hsep hq).mono_left (Set.Icc_subset_Icc_right hrk)
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · refine ⟨hrs, fun j hj => ?_, ?_⟩
      · have hjr : j < r := hj.2
        rw [Function.update_of_ne hjr.ne]
        exact (hdigit p hp).2.1 ⟨hj.1, hjr.trans_le hrk⟩
      · have hle : ε r ≤ maxLStarBlock L p.1 r := by
          rcases lt_or_eq_of_le hrk with hlt | heq
          · exact ((hdigit p hp).2.1 ⟨hrs, hlt⟩).le
          · rw [heq]
            exact (hdigit p hp).2.2.le
        simpa only [υ, Function.update_self] using
          (Nat.sub_lt (Nat.pos_of_ne_zero hr) Nat.zero_lt_one).trans_le hle
    · obtain ⟨hord, hmid, hend⟩ := hdigit q hq.1
      exact ⟨hord, fun j hj => (hold hq ⟨hj.1, hj.2.le⟩).trans (hmid hj),
        (hold hq ⟨hord, le_rfl⟩).trans_lt hend⟩
  · intro j hj
    have hεj : ε j ≠ 0 := by
      intro hzero
      apply hj
      by_cases hjr : j = r
      · subst j
        simp [hzero]
      · simpa only [υ, Function.update_of_ne hjr] using hzero
    have hc := hsupp hεj
    simp only [Set.mem_iUnion, exists_prop] at hc ⊢
    obtain ⟨q, hq, hjq⟩ := hc
    by_cases hqp : q = p
    · subst q
      exact ⟨(p.1, r), Set.mem_insert _ _, ⟨hjq.1, Nat.le_findGreatest hjq.2 hεj⟩⟩
    · exact ⟨q, Set.mem_insert_of_mem _ ⟨hq, by simpa using hqp⟩, hjq⟩

private theorem exists_reduction_in_tail {L : List ℕ} (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) {ε : ℕ → ℕ} {b : ℕ} {I : Set (ℕ × ℕ)}
    (hI : IsLStarBlockSum L I (fun i => if i < b then ε i else 0))
    (hbelow : ∀ p ∈ I, p.2 < b) (htail : ∀ i, b ≤ i → ε i = maxLStarBlock L b i)
    (M : ℕ) : ∃ r, M < r ∧ 1 ≤ ε r ∧ Function.update ε r (ε r - 1) ∈ lStarClosure L := by
  classical
  let N := L.length
  have hN : 1 ≤ N := by omega
  let j := Nat.findGreatest (fun k => L.getD k 0 ≠ 0) (N - 1)
  have hj : j < N := (Nat.findGreatest_le _).trans_lt (Nat.sub_lt (by omega) Nat.zero_lt_one)
  have hjpos : L.getD j 0 ≠ 0 :=
    Nat.findGreatest_spec (P := fun k => L.getD k 0 ≠ 0) (Nat.zero_le _) he
  let q := M + 1
  let a := b + q * N
  let c := a + N
  let r := a + j
  have hMa : M < a := by
    have hq : q * 1 ≤ q * N := Nat.mul_le_mul_left q hN
    simp only [Nat.mul_one] at hq
    dsimp [a, q] at *
    omega
  have hba : b ≤ a := Nat.le_add_right _ _
  have hbr : b ≤ r := hba.trans (Nat.le_add_right _ _)
  have hrc : r < c := Nat.add_lt_add_left hj a
  have hphase {i : ℕ} (hia : a ≤ i) (hic : i < c) : ε i = L.getD (i - a) 0 := by
    have hsub : i - b = (i - a) + q * N := by dsimp [a] at *; omega
    rw [htail i (hba.trans hia), maxLStarBlock_of_le (hba.trans hia), hsub]
    change L.getD (((i - a) + q * N) % N) 0 = _
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [c] at hic; omega : i - a < N)]
  have hrpos : ε r ≠ 0 := by
    rw [hphase (show a ≤ r from Nat.le_add_right _ _) hrc]
    simpa only [r, Nat.add_sub_cancel_left] using hjpos
  have hgap {i : ℕ} (hri : r < i) (hic : i < c) : ε i = 0 := by
    have hia : a ≤ i := (Nat.le_add_right a j).trans hri.le
    rw [hphase hia hic]
    exact not_not.mp (Nat.findGreatest_is_greatest
      (show j < i - a by dsimp [r] at hri; omega)
      (show i - a ≤ N - 1 by dsimp [c] at hic; omega))
  let υ := Function.update ε r (ε r - 1)
  let η : ℕ → ℕ := fun i => if i < c then υ i else 0
  obtain ⟨hdisj, hdigit, hsupp⟩ := isLStarBlockSum_iff.mp hI
  have hprefix {i : ℕ} (hi : i < b) : η i = ε i := by
    have hir : i < r := hi.trans_le hbr
    simp only [η, υ, ite_eq_left (hir.trans hrc), Function.update_of_ne hir.ne]
  refine ⟨r, hMa.trans_le (Nat.le_add_right _ _), Nat.one_le_iff_ne_zero.mpr hrpos,
    mem_lStarClosure_iff.mpr (Or.inr ⟨c, insert (b, r) I, ?_, ?_, ?_⟩)⟩
  · change IsLStarBlockSum L (insert (b, r) I) η
    refine isLStarBlockSum_iff.mpr ⟨hdisj.insert ?_, ?_, ?_⟩
    · intro p hp _
      refine Set.disjoint_left.mpr fun i hi hip => ?_
      exact (not_lt_of_ge hi.1) (hip.2.trans_lt (hbelow p hp))
    · intro p hp
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · refine ⟨hbr, fun i hi => ?_, ?_⟩
        · change η i = maxLStarBlock L b i
          have hir : i < r := hi.2
          simpa only [η, υ, ite_eq_left (hir.trans hrc), Function.update_of_ne hir.ne] using
            htail i hi.1
        · simpa only [η, υ, ite_eq_left hrc, Function.update_self, ← htail r hbr] using
            Nat.sub_lt (Nat.pos_of_ne_zero hrpos) Nat.zero_lt_one
      · obtain ⟨hord, hmid, hend⟩ := hdigit p hp
        have hpb := hbelow p hp
        refine ⟨hord, fun i hi => ?_, ?_⟩
        · have hib := hi.2.trans hpb
          rw [hprefix hib]
          simpa only [ite_eq_left hib] using hmid hi
        · rw [hprefix hpb]
          simpa only [ite_eq_left hpb] using hend
    · intro i hi
      have hηi : η i ≠ 0 := hi
      simp only [Set.mem_iUnion, exists_prop]
      by_cases hib : i < b
      · rw [hprefix hib] at hηi
        have hcov := hsupp (show (if i < b then ε i else 0) ≠ 0 by
          simpa only [ite_eq_left hib] using hηi)
        simp only [Set.mem_iUnion, exists_prop] at hcov
        obtain ⟨p, hp, hip⟩ := hcov
        exact ⟨p, Set.mem_insert_of_mem _ hp, hip⟩
      · have hic : i < c := by
          by_contra hic
          exact hηi (ite_eq_right hic)
        have hir : i ≤ r := by
          by_contra hir
          have hri := lt_of_not_ge hir
          exact hηi (by simp only [η, υ, ite_eq_left hic, Function.update_of_ne hri.ne',
            hgap hri hic])
        exact ⟨(b, r), Set.mem_insert _ _, ⟨Nat.le_of_not_gt hib, hir⟩⟩
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact hrc
    · exact (hbelow p hp).trans (hbr.trans_lt hrc)
  · intro i hic
    have hbi : b ≤ i := hbr.trans (hrc.le.trans hic)
    have hcEq : c = b + (q + 1) * N := by simp only [c, a, Nat.add_mul, Nat.one_mul, add_assoc]
    have hsub : i - b = (i - c) + (q + 1) * N := by omega
    rw [Function.update_of_ne (hrc.trans_le hic).ne', htail i hbi,
      maxLStarBlock_of_le hbi, maxLStarBlock_of_le hic, hsub]
    change L.getD (((i - c) + (q + 1) * N) % N) 0 = L.getD ((i - c) % N) 0
    rw [Nat.add_mul_mod_self_right]

/-- **Infinitely many unit reductions stay in the $L^\ast$-closure.** Let
$L = (e_1, \dots, e_N)$ be a list of natural numbers with $N \ge 2$ and $e_1 \ne 0$, and let
$E^* \subseteq \bar E^*$ be the $L^*$-collection and the $L^*$-closure determined by $L$. Let
$\varepsilon \in \bar E^*$, and suppose it is not the case that $\varepsilon \in E^*$ and
$\varepsilon$ has finite support. Then there are infinitely many indices $r$ such that
$\varepsilon_r \ge 1$ and the coefficient function obtained from $\varepsilon$ by lowering its
entry at $r$ by one lies in $\bar E^*$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 14 (`integers-2025-A25-lem-14`). -/
public theorem infinite_setOf_sub_single_mem_lStarClosure (L : List ℕ)
    (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) {ε : ℕ → ℕ} (hε : ε ∈ lStarClosure L)
    (hfin : ¬ (ε ∈ lStarCollection L ∧ ∃ M, ∀ i, M < i → ε i = 0)) :
    {r | 1 ≤ ε r ∧ Function.update ε r (ε r - 1) ∈ lStarClosure L}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  rcases mem_lStarClosure_iff.mp hε with hmem | ⟨b, I, hI, hbelow, htail⟩
  · have hunbounded : ∀ m, ∃ i, m < i ∧ ε i ≠ 0 := by
      by_contra! h
      exact hfin ⟨hmem, h⟩
    obtain ⟨I, hI⟩ := hmem.2
    obtain ⟨r, hrM, hr, hr0, J, hJ⟩ := exists_reduction_in_collection hI hunbounded M
    exact ⟨r, ⟨hr, mem_lStarClosure_iff.mpr (Or.inl ⟨hr0, J, hJ⟩)⟩, hrM⟩
  · obtain ⟨r, hrM, hr, hrmem⟩ := exists_reduction_in_tail hL he hI hbelow htail M
    exact ⟨r, ⟨hr, hrmem⟩, hrM⟩

end MetaMathlibExt
