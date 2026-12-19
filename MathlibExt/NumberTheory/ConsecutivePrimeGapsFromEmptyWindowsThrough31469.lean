/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Consecutive prime gaps and empty integer windows -/

namespace MetaMathlibExt
open Finset
private def lastP (a : ℕ) : List ℕ → ℕ
  | [] => a
  | b :: bs => lastP b bs

private def adj (a : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | b :: bs => (a, b) :: adj b bs

private def gaps (a : ℕ) (bs : List ℕ) :=
  (adj a bs).map fun t ↦ t.2 - t.1

private def vac (a b k : ℕ) (L : List ℕ) :=
  (Icc a b).filter fun x ↦ x + k ≤ b + 1 ∧ ∀ t ∈ L, ¬(x ≤ t ∧ t < x + k)

private theorem lastMem (a : ℕ) (l : List ℕ) : lastP a l ∈ a :: l := by
  induction l generalizing a with
  | nil => simp [lastP]
  | cons b l ih => exact List.mem_cons_of_mem _ (ih b)

private theorem lastLe {a : ℕ} {l : List ℕ} (hs : (a :: l).Pairwise (· < ·)) :
    a ≤ lastP a l := by
  rcases List.mem_cons.mp (lastMem a l) with e | e
  · exact e.ge
  · exact ((List.pairwise_cons.mp hs).1 _ e).le

private theorem upper {a : ℕ} {l : List ℕ} (hs : (a :: l).Pairwise (· < ·)) {x : ℕ}
    (hx : x ∈ a :: l) : x ≤ lastP a l := by
  induction l generalizing a with
  | nil => obtain rfl := List.mem_singleton.mp hx; exact le_rfl
  | cons b l ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact lastLe hs
    · exact ih (List.pairwise_cons.mp hs).2 h

private theorem splitVac {a b k : ℕ} {l : List ℕ} (hs : (a :: b :: l).Pairwise (· < ·))
    (hk : 0 < k) :
    vac a (lastP b l) k (a :: b :: l) = Ioc a (b - k) ∪ vac b (lastP b l) k (b :: l) := by
  obtain ⟨al, bl⟩ := List.pairwise_cons.mp hs
  have ab := al b List.mem_cons_self; have bz := lastLe bl
  have rest := (List.pairwise_cons.mp bl).1
  ext x; simp only [vac, mem_filter, mem_Icc, mem_union, mem_Ioc, List.forall_mem_cons]
  constructor
  · rintro ⟨⟨ax, xz⟩, endx, na, nb, other⟩; by_cases xb : x ≤ b
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨⟨by omega, xz⟩, endx, nb, other⟩
  · rintro (⟨ax, ex⟩ | ⟨⟨bx, xz⟩, ex, nb, rest'⟩)
    · refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, ?_⟩; intro t ht;
      have := rest t ht; omega
    · exact ⟨⟨by omega, xz⟩, ex, by omega, nb, rest'⟩

private def windowSum (l : List ℕ) (k : ℕ) :=
  (l.map fun g ↦ g - k).sum

private theorem windows {a : ℕ} {l : List ℕ} (k : ℕ) (hk : 0 < k)
    (hs : (a :: l).Pairwise (· < ·)) :
    (vac a (lastP a l) k (a :: l)).card = windowSum (gaps a l) k := by
  induction l generalizing a with
  | nil => simp [vac, lastP, gaps, adj, windowSum, hk]
  | cons b l ih =>
    change (vac a (lastP b l) k (a :: b :: l)).card = _
    have dis : Disjoint (Ioc a (b - k)) (vac b (lastP b l) k (b :: l)) := by
      rw [disjoint_left]; intro x hx hv; have := (mem_Ioc.mp hx).2;
      have := (mem_Icc.mp (mem_filter.mp hv).1).1; have := (mem_Ioc.mp hx).1; omega
    rw [splitVac hs hk, card_union_of_disjoint dis, Nat.card_Ioc,
      ih (List.pairwise_cons.mp hs).2]
    change b - k - a + windowSum (gaps b l) k = b - a - k + windowSum (gaps b l) k
    congr 1; omega

private theorem derivative (l : List ℕ) (g : ℕ) (hg : 2 ≤ g) :
    (l.count g : ℤ) =
      (windowSum l (g - 1) : ℤ) - 2 * (windowSum l g) + (windowSum l (g + 1) : ℤ) := by
  induction l with
  | nil => simp [windowSum]
  | cons a l
    ih =>
    simp only [List.count_cons, windowSum, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih]; by_cases eq : a = g
    · subst a; simp; omega
    · simp only [beq_iff_eq, ite_eq_right eq, Nat.cast_zero]; omega

private theorem grouped (l : List ℕ) (k b : ℕ) (hb : ∀ g ∈ l, g ≤ b) :
    windowSum l k = ∑ g ∈ range (b + 1), l.count g * (g - k) := by
  induction l with
  | nil => simp [windowSum]
  | cons a l ih =>
    have le := hb a List.mem_cons_self;
    have ok (g) (h : g ∈ l) : g ≤ b := hb g (List.mem_cons_of_mem _ h)
    change (a - k) + windowSum l k = _; rw [ih ok];
    simp only [List.count_cons, beq_iff_eq, add_mul, Finset.sum_add_distrib]
    have e (g : ℕ) : (if a = g then 1 else 0) * (g - k) = if a = g then g - k else 0 := by
      split_ifs <;> simp
    simp_rw [e]; rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]; omega

private def tailPrimes (p : ℕ) :=
  (List.range' 3 (p - 2)).filter (fun n ↦ decide n.Prime)

private theorem memTail {p n : ℕ} (hp : 2 ≤ p) : n ∈ tailPrimes p ↔ 2 < n ∧ n ≤ p ∧ n.Prime := by
  simp only [tailPrimes, List.mem_filter, List.mem_range', one_mul, decide_eq_true_eq];
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, pn⟩; exact ⟨by omega, by omega, pn⟩
  · rintro ⟨l, u, pn⟩; exact ⟨⟨n - 3, by omega, by omega⟩, pn⟩

private theorem sort (p : ℕ) (hp : 2 ≤ p) : (2 :: tailPrimes p).Pairwise (· < ·) := by
  apply List.pairwise_cons.mpr; constructor
  · intro n h; exact (memTail hp |>.mp h).1
  · exact (List.pairwise_lt_range' 1 (by decide)).sublist List.filter_sublist

private theorem endpoint (p : ℕ) (pp : p.Prime) : lastP 2 (tailPrimes p) = p := by
  have hp := pp.two_le; apply le_antisymm
  · rcases List.mem_cons.mp (lastMem 2 (tailPrimes p)) with e | e; · omega
    exact ((memTail hp).mp e).2.1
  · apply upper (sort p hp); by_cases e : p = 2; · simp [e]
    exact List.mem_cons_of_mem _ ((memTail hp).mpr ⟨by omega, le_rfl, pp⟩)

private def W (p k : ℕ) :=
  ((Icc 2 p).filter (fun a ↦ a + k ≤ p + 1 ∧ ∀ i ∈ range k, ¬(a + i).Prime)).card

private theorem identification (p k : ℕ) (pp : p.Prime) (hk : 0 < k) :
    W p k = windowSum (gaps 2 (tailPrimes p)) k := by
  have eq :
    (Icc 2 p).filter (fun a ↦ a + k ≤ p + 1 ∧ ∀ i ∈ range k, ¬(a + i).Prime) =
      vac 2 p k (2 :: tailPrimes p) := by
    apply filter_congr; intro a ha; obtain ⟨lo, hi⟩ := mem_Icc.mp ha; constructor
    · rintro ⟨bound, h⟩; refine ⟨bound, ?_⟩; intro t ht vin;
      have prm : t.Prime := by
        rcases List.mem_cons.mp ht with rfl | h'; · decide
        exact ((memTail pp.two_le).mp h').2.2
      have e : t = a + (t - a) := by omega
      exact h (t - a) (mem_range.mpr (by omega)) (e ▸ prm)
    · rintro ⟨b, h⟩; refine ⟨b, ?_⟩; intro i hi pi; have lt := mem_range.mp hi
      apply h (a + i) _ ⟨by omega, by omega⟩
      by_cases e : a + i = 2; · simp [e]
      exact List.mem_cons_of_mem _ ((memTail pp.two_le).mpr ⟨by omega, by omega, pi⟩)
  rw [W, eq]; simpa only [endpoint p pp] using windows k hk (sort p pp.two_le)

private theorem boundedGaps (p : ℕ) (pp : p.Prime) : ∀ g ∈ gaps 2 (tailPrimes p), g ≤ p := by
  have gen (a : ℕ) (l : List ℕ) (h : ∀ n ∈ a :: l, n ≤ p) : ∀ g ∈ gaps a l, g ≤ p := by
    induction l generalizing a with
    | nil => simp [gaps, adj]
    | cons b l ih =>
      intro g hg; change g ∈ (b - a) :: gaps b l at hg;
      rcases List.mem_cons.mp hg with rfl | hg
      · exact (Nat.sub_le _ _).trans (h b (by simp))
      · exact ih _ (fun n hn ↦ h n (List.mem_cons_of_mem _ hn)) _ hg
  exact gen _ _ (fun n hn ↦ endpoint _ pp ▸ upper (sort _ pp.two_le) hn)

private def trial : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial.all (fun p ↦ p == n || n % p != 0)

private theorem small_spec {n : ℕ} (bound : n ≤ 31469) : smallPrime n = true ↔ n.Prime := by
  have table : ∀ p : Fin 178, p.val.Prime → p.val ∈ trial := by decide +kernel
  have primeTable : ∀ p ∈ trial, Nat.Prime p := by decide +kernel
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hn, h⟩; by_contra notPrime
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) notPrime
    have lt : n.minFac < 178 := by nlinarith
    have prm := Nat.minFac_prime (by omega : n ≠ 1)
    rcases h _ (table ⟨_, lt⟩ prm) with e | e
    · exact notPrime (e ▸ prm)
    · exact e (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro h; refine ⟨h.two_le, ?_⟩; intro p hp
    by_cases eq : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (primeTable p hp) h).mp eq)
    · exact Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp eq)

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 31469 then smallPrime n else decide n.Prime

private theorem test_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime; split <;> rename_i h
  · exact small_spec h
  · simp

private theorem neighbors (a : ℕ) (l : List ℕ) : adj a l = (a :: l).zip l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [adj, ih]; rfl

private def fastTail (p : ℕ) :=
  (List.range' 3 (p - 2)).filter testPrime

private theorem fast_eq (p : ℕ) : tailPrimes p = fastTail p := by
  apply List.filter_congr
  intro n _; exact Bool.eq_iff_iff.mpr (by simp [test_spec])

private abbrev N : ℕ :=
  31469

private def ks : Fin 12 → ℕ :=
  ![1, 2, 3, 10, 20, 30, 40, 50, 60, 70, 71, 72]

private def sizes : Fin 12 → ℕ :=
  ![28082, 24698, 21799, 7992, 1714, 298, 70, 26, 12, 2, 1, 0]

private abbrev Pair :=
  ℕ × ℕ

private def records (l : List Pair) : List Pair :=
  (l.foldl (fun (s : ℕ × List Pair) t ↦ if s.1 < t.2 - t.1 then (t.2 - t.1, t :: s.2) else s)
        (0, [])).2.reverse

private def recorded : List Pair :=
  [(2, 3), (3, 5), (7, 11), (23, 29), (89, 97), (113, 127), (523, 541), (887, 907),
    (1129, 1151), (1327, 1361), (9551, 9587), (15683, 15727), (19609, 19661), (31397, 31469)]

private def Cert (l : List ℕ) : Prop :=
  1 + l.length = 3386 ∧
    records (adj 2 l) = recorded ∧
      (gaps 2 l).count 2 = 485 ∧
        (gaps 2 l).count 6 = 758 ∧
          (adj 2 l).filter (fun t ↦ t.2 - t.1 == 72) = [(31397, 31469)] ∧
            (∀ i : Fin 12, windowSum (gaps 2 l) (ks i) = sizes i)

set_option maxRecDepth 65536 in
private theorem nums : Cert (fastTail N) := by unfold Cert; decide +kernel

private theorem numActual : Cert (tailPrimes N) :=
  Eq.mpr (congrArg Cert (fast_eq N)) nums

private theorem baseprime : Nat.Prime 31469 := by norm_num

private theorem numerical (p : ℕ) (hp : p.Prime) (c : Cert (tailPrimes p)) :
    let l := tailPrimes p
    let ns := (2 :: l).zip l
    let ds := ns.map fun t ↦ t.2 - t.1
    (2 :: l).length = 3386 ∧
      records ns = recorded ∧
        ds.count 2 = 485 ∧
          ds.count 6 = 758 ∧
            ns.filter (fun t ↦ t.2 - t.1 == 72) = [(31397, 31469)] ∧
              ∀ i : Fin 12, W p (ks i) = sizes i := by
  dsimp only
  rw [← neighbors]
  obtain ⟨hlen, hr, h2, h6, h72, hw⟩ := c
  refine ⟨by simpa only [List.length_cons, Nat.add_comm] using hlen, hr, h2, h6, h72, ?_⟩
  intro i;
  exact (identification p (ks i) hp ((by decide : ∀ j : Fin 12, 0 < ks j) i)).trans (hw i)

private theorem laws (p : ℕ) (pp : p.Prime) :
    (∀ k : ℕ,
        0 < k → W p k = ∑ g ∈ range (p + 1), (gaps 2 (tailPrimes p)).count g * (g - k)) ∧
      (∀ g : ℕ,
        2 ≤ g →
          ((gaps 2 (tailPrimes p)).count g : ℤ) =
            (W p (g - 1) : ℤ) - 2 * (W p g) + (W p (g + 1) : ℤ)) := by
  constructor
  · intro k hk; exact (identification _ _ pp hk).trans (grouped _ _ _ (boundedGaps p pp))
  · intro g hg;
    rw [identification p (g - 1) pp (by omega), identification p g pp (by omega),
      identification p (g + 1) pp (by omega)];
    exact derivative _ _ hg

/-- **Recovering consecutive prime gaps from empty windows through 31469**

For a prime endpoint $P\le31469$, let $h_P(g)$ count adjacent primes up to $P$ at distance
$g$, and $W_k(P)$ count prime-free intervals of $k\ge1$ consecutive integers in $[2,P]$.
Then $W_k=\sum_g h_P(g)\max(g-k,0)$, so $h_P(g)=W_{g-1}-2W_g+W_{g+1}$ for $g\ge2$.
Through 31469 there are 3386 primes. The successive strictly larger gap lengths are
$1,2,4,6,8,14,18,20,22,34,36,44,52,72$. The unique gap of length 72 runs from 31397
to 31469: it contains 71 interior integers. At this endpoint $h_P(2)=485$, $h_P(6)=758$
and $W_{70}=2$, $W_{71}=1$, $W_{72}=0$.

Source: Don Zagier, [The First 50 Million Prime Numbers](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF03039306/fulltext.pdf#page=5),
printed p. 11 and Remark (11), pp. 17–18. The window counts use consecutive primes and
integer endpoints; they are not estimates for larger gaps. -/
public theorem consecutive_prime_gaps_from_empty_windows_through_31469 :
    let tail (p : ℕ) := (List.range' 3 (p - 2)).filter (fun n ↦ decide n.Prime)
    let pairs (p : ℕ) := (2 :: tail p).zip (tail p)
    let h (p g : ℕ) := ((pairs p).map (fun t ↦ t.2 - t.1)).count g
    let W (p k : ℕ) :=
      ((Icc 2 p).filter (fun x ↦ x + k ≤ p + 1 ∧ ∀ i ∈ range k, ¬(x + i).Prime)).card
    let records (p : ℕ) :=
      ((pairs p).foldl
            (fun (s : ℕ × List (ℕ × ℕ)) t ↦
              if s.1 < t.2 - t.1 then (t.2 - t.1, t :: s.2) else s)
            (0, [])).2.reverse
    let ks : Fin 12 → ℕ := ![1, 2, 3, 10, 20, 30, 40, 50, 60, 70, 71, 72]
    (∀ p ∈ (31469 : ℕ).primesLE,
        (∀ k : ℕ, 0 < k → W p k = ∑ g ∈ range (p + 1), h p g * (g - k)) ∧
          (∀ g : ℕ,
            2 ≤ g → (h p g : ℤ) = (W p (g - 1) : ℤ) - 2 * (W p g) + (W p (g + 1) : ℤ))) ∧
      (2 :: tail 31469).length = 3386 ∧
        records 31469 =
            [(2, 3), (3, 5), (7, 11), (23, 29), (89, 97), (113, 127), (523, 541), (887, 907),
              (1129, 1151), (1327, 1361), (9551, 9587), (15683, 15727), (19609, 19661),
              (31397, 31469)] ∧
          h 31469 2 = 485 ∧
            h 31469 6 = 758 ∧
              ((pairs 31469).filter (fun t ↦ t.2 - t.1 == 72)) = [(31397, 31469)] ∧
                ∀ i : Fin 12,
                  W 31469 (ks i) =
                    ![28082, 24698, 21799, 7992, 1714, 298, 70, 26, 12, 2, 1, 0] i := by
  intro tl pairs h win rec ks'
  constructor
  · intro p hp;
    have eq (g : ℕ) : h p g = (gaps 2 (tailPrimes p)).count g := by
      change (((2 :: tailPrimes p).zip (tailPrimes p)).map _).count _ = _; rw [← neighbors];
      rfl
    simp only [eq]; exact laws p (Nat.mem_primesLE.mp hp).2
  · exact numerical N baseprime numActual

end MetaMathlibExt
