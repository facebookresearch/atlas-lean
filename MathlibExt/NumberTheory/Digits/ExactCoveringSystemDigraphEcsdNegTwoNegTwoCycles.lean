/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Cycles of exact covering system digraphs with slope -2

The cyclic vertices, residue representatives, modular orbit cycles, and scaling of
cycles of `G(-2n, -2n + a)` for odd natural numbers `a`.

Statements from Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of Integers*, INTEGERS 26 (2026), Article A107.
-/

namespace MetaMathlibExt

private def rep (a : ℕ) (x : ℤ) : ℤ :=
  (x + ((a : ℤ) - 1) / 3) % a - ((a : ℤ) - 1) / 3

private theorem rep_bounds (a : ℕ) (ha : 0 < a) (x : ℤ) :
    -(a : ℤ) < 3 * rep a x ∧ 3 * rep a x ≤ 2 * a := by
  have hpos : 0 < (a : ℤ) := by omega
  have h₁ := Int.emod_nonneg (x + ((a : ℤ) - 1) / 3) (ne_of_gt hpos)
  have h₂ := Int.emod_lt_of_pos (x + ((a : ℤ) - 1) / 3) hpos
  dsimp [rep]
  omega

private theorem rep_congr (a : ℕ) (x : ℤ) : rep a x ≡ x [ZMOD a] := by
  dsimp [rep]
  exact (Int.mod_modEq _ _).sub_right _ |>.trans (by simp)

private theorem rep_eq (a : ℕ) (x y : ℤ) (h : x ≡ y [ZMOD a]) :
    rep a x = rep a y := by
  dsimp [rep]
  exact congrArg (· - ((a : ℤ) - 1) / 3) (h.add_right _)

private theorem rep_self (a : ℕ) (x : ℤ)
    (hl : -(a : ℤ) < 3 * x) (hu : 3 * x ≤ 2 * a) : rep a x = x := by
  dsimp [rep]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem rep_step (a : ℕ) (ha : Odd a) (x : ℤ)
    (hl : -(a : ℤ) < 3 * x) (hu : 3 * x < 2 * a) :
    ecsdAdj ![-2, -2] ![0, (a : ℤ)] x (rep a (-2 * x)) ∧
      -(a : ℤ) < 3 * rep a (-2 * x) ∧ 3 * rep a (-2 * x) < 2 * a := by
  have hap : 0 < a := ha.pos
  have hb := rep_bounds a hap (-2 * x)
  have hc := rep_congr a (-2 * x)
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hc
  have he : rep a (-2 * x) = -2 * x ∨ rep a (-2 * x) = -2 * x + a := by
    have hap' : 0 < (a : ℤ) := by omega
    have ht' : t = 0 ∨ t = -1 := by
      by_cases h₀ : 0 ≤ t
      · have hm := mul_nonneg (le_of_lt hap') h₀
        have hm₁ : t ≥ 1 → (a : ℤ) ≤ a * t := by
          intro h
          exact le_mul_of_one_le_right (le_of_lt hap') h
        omega
      · have hm₁ : t ≤ -2 → a * t ≤ -2 * (a : ℤ) := by
          intro h
          calc
            a * t ≤ a * (-2) := mul_le_mul_of_nonneg_left h (le_of_lt hap')
            _ = -2 * (a : ℤ) := by omega
        omega
    rcases ht' with rfl | rfl <;> simp only [mul_zero, mul_neg_one] at ht <;> omega
  have hodd : (a : ℤ) % 2 = 1 := by
    rw [← Int.odd_iff]
    exact_mod_cast ha
  refine ⟨(ecsdAdj_two _ _ _ _ _ _).mpr (by simpa using he), hb.1, ?_⟩
  rcases he with h | h <;> omega

private theorem neg_two_order_pos (a : ℕ) (ha : Odd a) :
    0 < orderOf (-2 : ZMod a) := by
  have : NeZero a := ⟨ne_of_gt ha.pos⟩
  have hunit : IsUnit (-2 : ZMod a) := by
    apply IsUnit.neg
    exact (ZMod.isUnit_iff_coprime 2 a).mpr (Nat.coprime_two_left.mpr ha)
  exact hunit.isOfFinOrder.orderOf_pos

private theorem orbit_step (a : ℕ) (b : ℤ) (k : ℕ) :
    rep a (b * (-2) ^ (k + 1)) = rep a (-2 * rep a (b * (-2) ^ k)) := by
  apply rep_eq
  have h := (rep_congr a (b * (-2) ^ k)).mul_left (-2)
  simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h.symm

private theorem orbit_bounds (a : ℕ) (ha : Odd a) (b : ℤ)
    (hl : -(a : ℤ) < 3 * b) (hu : 3 * b < 2 * a) (k : ℕ) :
    -(a : ℤ) < 3 * rep a (b * (-2) ^ k) ∧
      3 * rep a (b * (-2) ^ k) < 2 * a := by
  induction k with
  | zero => simpa [rep_self a b hl (le_of_lt hu)] using And.intro hl hu
  | succ k ih =>
    rw [orbit_step]
    exact (rep_step a ha _ ih.1 ih.2).2

private theorem orbit_edge (a : ℕ) (ha : Odd a) (b : ℤ)
    (hl : -(a : ℤ) < 3 * b) (hu : 3 * b < 2 * a) (k : ℕ) :
    ecsdAdj ![-2, -2] ![0, (a : ℤ)] (rep a (b * (-2) ^ k))
      (rep a (b * (-2) ^ (k + 1))) := by
  rw [orbit_step]
  have h := orbit_bounds a ha b hl hu k
  exact (rep_step a ha _ h.1 h.2).1

private theorem outside_edge (a : ℕ) (m n : ℤ)
    (he : ecsdAdj ![-2, -2] ![0, (a : ℤ)] m n)
    (hm : 3 * (a : ℤ) < |6 * m - a|) : |6 * m - a| < |6 * n - a| := by
  rw [ecsdAdj_two] at he
  rcases he with he | he <;>
    rcases le_total 0 (6 * m - a) with h | h <;>
    rcases le_total 0 (6 * n - a) with h' | h' <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h, h']
      at hm ⊢ <;> omega

private theorem cyclic_bounds (a : ℕ) (m : ℤ)
    (h : Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) m m) :
    -(a : ℤ) ≤ 3 * m ∧ 3 * m ≤ 2 * a := by
  by_contra hn
  have hm : 3 * (a : ℤ) < |6 * m - a| := by
    rcases le_total 0 (6 * m - a) with hh | hh <;>
      simp only [abs_of_nonneg, abs_of_nonpos, *] <;> omega
  have hg : ∀ {x y : ℤ},
      Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) x y →
      3 * (a : ℤ) < |6 * x - a| → |6 * x - a| < |6 * y - a| := by
    intro x y hxy
    induction hxy with
    | single he => exact outside_edge a _ _ he
    | tail hxy he ih =>
      intro hx
      have hi := ih hx
      exact hi.trans (outside_edge a _ _ he (hx.trans hi))
  exact (lt_irrefl _) (hg h hm)

private theorem orbit_walk (R : ℤ → ℤ → Prop) (f : ℕ → ℤ)
    (he : ∀ k, R (f k) (f (k + 1))) (n : ℕ) (hn : 0 < n) :
    Relation.TransGen R (f 0) (f n) := by
  have h : ∀ k, Relation.ReflTransGen R (f 0) (f k) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.tail (he k)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  exact Relation.TransGen.tail' (h k) (he k)

private theorem orbit_period (a : ℕ) (b : ℤ) :
    rep a (b * (-2) ^ orderOf (-2 : ZMod (a / Int.gcd a b))) = rep a b := by
  apply rep_eq
  have hp : (-2 : ℤ) ^ orderOf (-2 : ZMod (a / Int.gcd a b)) ≡
      1 [ZMOD (a / Int.gcd a b : ℕ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp
  have h := (hp.mul_left (b / (Int.gcd a b : ℤ))).mul_left' (c := (Int.gcd a b : ℤ))
  rw [Int.natCast_ediv, Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)] at h
  simpa only [← mul_assoc, Int.mul_ediv_cancel' (Int.gcd_dvd_right a b), mul_one] using h

private theorem orbit_inj (a : ℕ) (ha : 0 < a) (b : ℤ) :
    Set.InjOn (fun k : ℕ => rep a (b * (-2) ^ k))
      (Set.Iio (orderOf (-2 : ZMod (a / Int.gcd a b)))) := by
  intro i hi j hj hij
  dsimp only at hij
  have hr : rep a (b * (-2) ^ i) ≡ rep a (b * (-2) ^ j) [ZMOD a] := by
    rw [hij]
  have hc : b * (-2) ^ i ≡ b * (-2) ^ j [ZMOD a] :=
    (rep_congr a _).symm.trans (hr.trans (rep_congr a _))
  have hp := hc.cancel_left_div_gcd (by exact_mod_cast ha)
  rw [← Int.natCast_ediv] at hp
  apply pow_injOn_Iio_orderOf hi hj (x := (-2 : ZMod (a / Int.gcd a b)))
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hp
  simpa using he

private theorem cycle_of_orbit (R : ℤ → ℤ → Prop) (f : ℕ → ℤ) (n : ℕ)
    (hn : 0 < n) (hp : f n = f 0) (hi : Set.InjOn f (Set.Iio n))
    (he : ∀ k, R (f k) (f (k + 1))) : IsDigraphCycle R ((List.range n).map f) := by
  have hinj : ∀ i ∈ List.range n, ∀ j ∈ List.range n, f i = f j → i = j := by
    intro i hi' j hj' hij
    exact hi (List.mem_range.mp hi') (List.mem_range.mp hj') hij
  refine (isDigraphCycle_map_iff R f _ hinj).mpr ⟨by simpa using ne_of_gt hn, List.nodup_range, ?_⟩
  rw [← List.isChain_map, List.map_append, List.map_take]
  have hchain : ((List.range (n + 1)).map f).IsChain R := by
    rw [List.isChain_map, List.isChain_range_succ]
    intro k _
    exact he k
  have htake : ((List.range n).map f).take 1 = [f 0] := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
    simp [List.range_succ_eq_map]
  simpa only [List.range_succ, List.map_append, List.map_singleton, hp, htake] using hchain

private theorem orbit_cycle (a : ℕ) (ha : Odd a) (b : ℤ)
    (hl : -(a : ℤ) < 3 * b) (hu : 3 * b < 2 * a) :
    IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (a : ℤ)])
      ((List.range (orderOf (-2 : ZMod (a / Int.gcd a b)))).map
        fun k => rep a (b * (-2) ^ k)) := by
  have hg : Int.gcd a b ∣ a := by exact_mod_cast Int.gcd_dvd_left a b
  have hq : Odd (a / Int.gcd a b) := ha.of_dvd_nat (Nat.div_dvd_of_dvd hg)
  apply cycle_of_orbit _ _ _ (neg_two_order_pos _ hq)
  · simpa using orbit_period a b
  · exact orbit_inj a ha.pos b
  · exact orbit_edge a ha b hl hu

private theorem cyclic_iff (a : ℕ) (ha : Odd a) (m : ℤ) :
    Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) m m ↔
      -(a : ℤ) ≤ 3 * m ∧ 3 * m ≤ 2 * a := by
  refine ⟨cyclic_bounds a m, ?_⟩
  rintro ⟨hl, hu⟩
  by_cases he : 3 * m = -(a : ℤ)
  · apply Relation.TransGen.tail (b := -2 * m + 0) (Relation.TransGen.single ?_) ?_
    · exact (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl rfl)
    · apply (ecsdAdj_two _ _ _ _ _ _).mpr
      right
      omega
  by_cases he' : 3 * m = 2 * (a : ℤ)
  · apply Relation.TransGen.tail (b := -2 * m + a) (Relation.TransGen.single ?_) ?_
    · exact (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr rfl)
    · apply (ecsdAdj_two _ _ _ _ _ _).mpr
      left
      omega
  have hl' : -(a : ℤ) < 3 * m := by omega
  have hu' : 3 * m < 2 * a := by omega
  have hp : rep a (m * (-2) ^ orderOf (-2 : ZMod a)) = m := by
    calc
      rep a (m * (-2) ^ orderOf (-2 : ZMod a)) = rep a m := by
        apply rep_eq
        apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
        simp
      _ = m := rep_self a m hl' hu
  have h := orbit_walk (ecsdAdj ![-2, -2] ![0, (a : ℤ)])
    (fun k => rep a (m * (-2) ^ k)) (orbit_edge a ha m hl' hu') _ (neg_two_order_pos a ha)
  simpa only [hp, pow_zero, mul_one, rep_self a m hl' hu] using h

private theorem vertex_count (a : ℕ) (ha : Odd a) :
    {m : ℤ | Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) m m}.ncard =
      if 3 ∣ a then a + 1 else a := by
  have hs : {m : ℤ | Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) m m} =
      (Finset.Icc (-((a : ℤ) / 3)) (2 * (a : ℤ) / 3) : Set ℤ) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc, cyclic_iff a ha]
    omega
  rw [hs, Set.ncard_coe_finset, Int.card_Icc]
  split_ifs with hd
  · have hd' : (a : ℤ) % 3 = 0 := by
      apply Int.emod_eq_zero_of_dvd
      exact_mod_cast hd
    omega
  · have hd' : (a : ℤ) % 3 ≠ 0 := by
      intro h
      have h' := Int.dvd_iff_emod_eq_zero.mpr h
      exact hd (by exact_mod_cast h')
    omega

private theorem unique_rep (a : ℕ) (ha : Odd a) (c : ℤ)
    (hstrict : ∀ m : ℤ, -(a : ℤ) ≤ 3 * m → 3 * m ≤ 2 * a →
      m ≡ c [ZMOD a] → -(a : ℤ) < 3 * m) :
    ∃! m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) m m ∧
      m ≡ c [ZMOD a] := by
  have hb := rep_bounds a ha.pos c
  refine ⟨rep a c, ⟨(cyclic_iff a ha _).mpr ⟨le_of_lt hb.1, hb.2⟩, rep_congr a c⟩, ?_⟩
  rintro m ⟨hm, hc⟩
  have hm' := (cyclic_iff a ha m).mp hm
  rw [← rep_self a m (hstrict m hm'.1 hm'.2 hc) hm'.2]
  exact rep_eq a m c hc

/-- **Scaling cycles in two-rule affine digraphs.** Let $d_1,d_2,a,t$ be integers with
$t\ne 0$. A list of integers is a cycle of $G(d_1 n,d_2 n+a)$ if and only if multiplying each of
its vertices by $t$ gives a cycle of $G(d_1 n,d_2 n+ta)$. -/
public theorem ecsd_cycle_map_mul_iff (d₁ d₂ a t : ℤ) (ht : t ≠ 0) (c : List ℤ) :
    IsDigraphCycle (ecsdAdj ![d₁, d₂] ![0, a]) c ↔
      IsDigraphCycle (ecsdAdj ![d₁, d₂] ![0, t * a]) (c.map (t * ·)) := by
  have hinj : Function.Injective (t * ·) := mul_right_injective₀ ht
  have hadj : ∀ m n : ℤ, ecsdAdj ![d₁, d₂] ![0, t * a] (t * m) (t * n) ↔
      ecsdAdj ![d₁, d₂] ![0, a] m n := by
    intro m n
    rw [ecsdAdj_two, ecsdAdj_two]
    have h₀ : d₁ * (t * m) + 0 = t * (d₁ * m + 0) := by ring
    have h₁ : d₂ * (t * m) + t * a = t * (d₂ * m + a) := by ring
    rw [h₀, h₁, hinj.eq_iff, hinj.eq_iff]
  have hbase := isDigraphCycle_map_iff (ecsdAdj ![d₁, d₂] ![0, a]) id c (fun _ _ _ _ h => h)
  simp only [List.map_id, id_eq] at hbase
  rw [hbase, isDigraphCycle_map_iff _ _ _ (fun _ _ _ _ h => hinj h)]
  simp only [hadj]

@[expose] public section

/-- **Cycles of $G(-2n, -2n + a)$.** Let $a$ be an odd natural number and $G = G(-2n, -2n + a)$.
A cycle of $G$ is a list $(c_1, \dots, c_t)$, $t \ge 1$, of distinct integers with edges
$c_1 \to c_2, \dots, c_{t-1} \to c_t$ and $c_t \to c_1$; a vertex is cyclic if it lies on a
cycle. For an integer $x$ let $\hat{x}$ be the representative of $x$ modulo $a$ in the interval
$(-a/3, 2a/3]$, and let $\operatorname{ord}_q(-2)$ be the multiplicative order of $-2$ modulo
$q$. Then:
(i) for every integer $m$, $G$ has a loop at $m$ iff $m = 0$ or $3m = a$;
(ii) an integer $m$ is cyclic iff $-a \le 3m \le 2a$;
(iii) if $3 \nmid a$, then $G$ has exactly $a$ cyclic vertices and each residue class modulo
$a$ contains exactly one of them; if $3 \mid a$, then $G$ has exactly $a + 1$ cyclic vertices,
each residue class modulo $a$ other than the class of $2a/3$ contains exactly one of them, and
the two-vertex list $(-a/3, 2a/3)$ is a cycle of $G$;
(iv) the list $(\widehat{(-2)^k})_{0 \le k < \operatorname{ord}_a(-2)}$ is a cycle of $G$, and
for every integer $b$ with $-a < 3b < 2a$, $b \ne 0$ and $3b \ne a$, so is the list
$(\widehat{b(-2)^k})_{0 \le k < \operatorname{ord}_{a/\gcd(a, b)}(-2)}$;
(v) if $a = t a'$ with $t, a' \in \mathbb{N}$, then a list $C$ of integers is a cycle of
$G(-2n, -2n + a')$ iff the list $tC$ obtained by multiplying every entry by $t$ is a cycle of
$G$.

The paper also assumes $a'$ odd in (v); this follows from $a$ odd.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 10
(`integers-2026-A107-thm-10`). -/
public theorem ecsd_neg_two_neg_two_cycles (a : ℕ) (ha : Odd a) :
    (∀ m : ℤ, ecsdAdj ![-2, -2] ![0, (a : ℤ)] m m ↔ m = 0 ∨ 3 * m = a) ∧
    (∀ m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) m m ↔
      -(a : ℤ) ≤ 3 * m ∧ 3 * m ≤ 2 * a) ∧
    (¬ 3 ∣ a →
      {m : ℤ | Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) m m}.ncard = a ∧
      ∀ c : ℤ, ∃! m : ℤ,
        Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) m m ∧ m ≡ c [ZMOD a]) ∧
    (3 ∣ a →
      {m : ℤ | Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) m m}.ncard = a + 1 ∧
      (∀ c : ℤ, ¬ c ≡ 2 * ((a : ℤ) / 3) [ZMOD a] → ∃! m : ℤ,
        Relation.TransGen (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) m m ∧ m ≡ c [ZMOD a]) ∧
      IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) [-((a : ℤ) / 3), 2 * ((a : ℤ) / 3)]) ∧
    IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (a : ℤ)])
      ((List.range (orderOf (-2 : ZMod a))).map
        fun k => ((-2) ^ k + ((a : ℤ) - 1) / 3) % a - ((a : ℤ) - 1) / 3) ∧
    (∀ b : ℤ, -(a : ℤ) < 3 * b → 3 * b < 2 * a → b ≠ 0 → 3 * b ≠ a →
      IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (a : ℤ)])
        ((List.range (orderOf (-2 : ZMod (a / Int.gcd a b)))).map
          fun k => (b * (-2) ^ k + ((a : ℤ) - 1) / 3) % a - ((a : ℤ) - 1) / 3)) ∧
    ∀ a' t : ℕ, a = t * a' → ∀ c : List ℤ,
      (IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (a' : ℤ)]) c ↔
        IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (a : ℤ)]) (c.map ((t : ℤ) * ·)))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [ecsdAdj_two]
    omega
  · exact cyclic_iff a ha
  · intro hd
    refine ⟨by rw [vertex_count a ha, ite_eq_right hd], ?_⟩
    intro c
    apply unique_rep a ha c
    intro m hl _ _
    have hmod : (a : ℤ) % 3 ≠ 0 := by
      intro h
      exact hd (by exact_mod_cast Int.dvd_iff_emod_eq_zero.mpr h)
    omega
  · intro hd
    have hmod : (a : ℤ) % 3 = 0 :=
      Int.emod_eq_zero_of_dvd (by exact_mod_cast hd)
    refine ⟨by rw [vertex_count a ha, ite_eq_left hd], ?_, ?_⟩
    · intro c hc
      apply unique_rep a ha c
      intro m hl _ hm
      by_contra hn
      have he : m = -((a : ℤ) / 3) := by omega
      apply hc
      apply hm.symm.trans
      rw [he, Int.modEq_iff_dvd]
      refine ⟨1, ?_⟩
      omega
    · rw [isDigraphCycle_pair, ecsdAdj_two, ecsdAdj_two]
      have hp := ha.pos
      refine ⟨by omega, Or.inl (by omega), Or.inr (by omega)⟩
  · by_cases h₁ : a = 1
    · subst a
      have ho : orderOf (-2 : ZMod 1) = 1 := by
        rw [orderOf_eq_one_iff]
        exact Subsingleton.elim _ _
      simp [ho, isDigraphCycle_singleton, ecsdAdj_two]
    · have ha₃ : 3 ≤ a := by
        obtain ⟨k, hk⟩ := ha
        omega
      have h := orbit_cycle a ha 1 (by omega) (by omega)
      rw [Int.gcd_one_right, Nat.div_one] at h
      simpa [rep] using h
  · intro b hl hu _ _
    exact orbit_cycle a ha b hl hu
  · intro a' t hat c
    have ht : t ≠ 0 := fun h => ha.pos.ne' (by simpa [h] using hat)
    simpa only [hat, Nat.cast_mul] using
      ecsd_cycle_map_mul_iff (-2) (-2) a' t (by exact_mod_cast ht) c


end

end MetaMathlibExt
