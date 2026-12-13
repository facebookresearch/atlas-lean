/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# The rational first-order sieve for ternary forms over the field of two elements
-/

namespace TernaryFirstJet
open Finset
private abbrev K :=
  ZMod 2

private abbrev J :=
  TrivSqZeroExt K (K × K)

private instance instJetFintype : Fintype J :=
  inferInstanceAs (Fintype (K × (K × K)))

private instance instJetDecEq : DecidableEq J :=
  inferInstanceAs (DecidableEq (K × (K × K)))

private abbrev P :=
  Fin 7

private abbrev I (d : ℕ) :=
  Σ a : Fin (d + 1), Fin (d - a.val + 1)

private def base : P → Fin 3 → K :=
  ![![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]

private def ch : P → Fin 3 :=
  ![2, 1, 1, 0, 0, 0, 0]

private def coord (p : P) (i : Fin 3) : J :=
  ⟨base p i,
    if i = ch p then (0, 0)
    else if i.val = (if ch p = 0 then 1 else 0) then (1, 0) else (0, 1)⟩

private def col (d : ℕ) (u : I d) (p : P) : J :=
  coord p 0 ^ u.1.val * coord p 1 ^ u.2.val * coord p 2 ^ (d - u.1.val - u.2.val)

private def jet (d : ℕ) : (I d → K) →ₗ[K] (P → J)
    where
  toFun f p := ∑ u : I d, f u • col d u p
  map_add' x y := by ext p : 1; simp [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' x y := by ext p : 1; simp [Pi.smul_apply, smul_sum, smul_smul]

private def shift (d : ℕ) (i : Fin 3) (u : I d) : I (d + 1) :=
  let a := u.1.val
  let b := u.2.val
  ⟨⟨a + (if i = 0 then 1 else 0), by dsimp [a]; have := u.1.isLt; split_ifs <;> omega⟩,
    ⟨b + (if i = 1 then 1 else 0), by
      dsimp [a, b]; have := u.2.isLt; have := u.1.isLt
      fin_cases i <;> simp <;> omega⟩⟩

private lemma shiftCol (d : ℕ) (u : I d) (p : P) (i : Fin 3) :
    col (d + 1) (shift d i u) p = col d u p * coord p i := by
  have a := u.1.isLt; have b := u.2.isLt; fin_cases i
  · simp [shift, col, pow_succ]; ring
  · simp only [col, Fin.isValue, shift, Fin.mk_one, one_ne_zero, ↓dreduceIte, Nat.add_zero,
      ↓reduceIte, pow_succ]
    rw [show d + 1 - u.1.val - (u.2.val + 1) = d - u.1.val - u.2.val by omega]; ring
  · simp only [col, Fin.isValue, shift, Fin.reduceFinMk, Fin.reduceEq, ↓dreduceIte,
      Nat.add_zero, ↓reduceIte, add_zero]
    rw [show d + 1 - u.1.val - u.2.val = (d - u.1.val - u.2.val) + 1 by omega, pow_succ]
    ring

private lemma liftForm {d : ℕ} (f : I d → K) (i : Fin 3) :
    ∃ g : I (d + 1) → K, ∀ p, jet (d + 1) g p = jet d f p * coord p i := by
  refine ⟨∑ u : I d, Pi.single (shift d i u) (f u), ?_⟩; intro p
  rw [map_sum, Finset.sum_apply]; change _ = (∑ u : I d, f u • col d u p) * coord p i
  rw [sum_mul]; apply sum_congr rfl; intro u _
  change
    (∑ t : I (d + 1),
        (Pi.single (M := fun _ : I (d + 1) => K) (shift d i u) (f u)) t •
          col (d + 1) t p) =
      _
  rw [sum_eq_single (shift d i u)]
  · rw [Pi.single_eq_same, shiftCol]
    have h : ∀ c : K, ∀ a b : J, c • (a * b) = (c • a) * b := by decide +kernel
    exact h ..
  · intro b _ n; rw [Pi.single_eq_of_ne n, zero_smul]
  · simp

private lemma step {d : ℕ} (h : Function.Surjective (jet d)) :
    Function.Surjective (jet (d + 1)) := by
  classical
  have coordOne : ∀ p : P, coord p (ch p) = 1 := by decide +kernel
  intro v; choose f hf using (fun p : P => h (Pi.single p (v p)))
  choose g hg using (fun p : P => liftForm (f p) (ch p)); refine ⟨∑ p : P, g p, ?_⟩
  ext p : 1; rw [map_sum, Finset.sum_apply, sum_eq_single p]
  · rw [hg, hf, Pi.single_eq_same, coordOne, mul_one]
  · intro q _ n; rw [hg, hf, Pi.single_eq_of_ne n.symm, zero_mul]
  · simp

private def bits (n : ℕ) (i : ℕ) : K :=
  if n.testBit i then 1 else 0

private def unpack (n : ℕ) (p : P) : J :=
  ⟨bits n (3 * p.val), (bits n (3 * p.val + 1), bits n (3 * p.val + 2))⟩

private lemma xorB (n m i : ℕ) : bits (n ^^^ m) i = bits n i + bits m i := by
  unfold bits
  rw [Nat.testBit_xor]; cases n.testBit i <;> cases m.testBit i <;> decide

private lemma unpackXor (n m : ℕ) : unpack (n ^^^ m) = unpack n + unpack m := by
  funext p
  exact Prod.ext (xorB ..) (Prod.ext (xorB ..) (xorB ..))

private def packIdx (d a b : ℕ) : ℕ :=
  a * (2 * d + 3 - a) / 2 + b

private lemma cardI (d : ℕ) : Fintype.card (I d) = (d + 2).choose 2 := by
  simp only [I, Fintype.card_sigma, Fintype.card_fin]
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
    rw [show d + 1 + 2 = (d + 2) + 1 by omega, Nat.choose_succ_succ (d + 2) 1,
      Nat.choose_one_right]

private def basisJ : Fin 3 → J :=
  ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]

private def columns : P → Fin 3 → ℕ :=
  ![![6533, 110912, 13066], ![25384, 210176, 12692], ![8968, 78080, 12940],
    ![1290240, 553728, 276864], ![110592, 13056, 108928], ![208896, 217856, 12672],
    ![77824, 70400, 74112]]

private def witness (p : P) (i : Fin 3) (u : I 5) : K :=
  bits (columns p i) (packIdx 5 u.1.val u.2.val)

private lemma imCols :
    ∀ p : P,
      ∀ i : Fin 3, ∀ v : P, jet 5 (witness p i) v = if v = p then basisJ i else 0 :=
  by decide +kernel

private lemma five : Function.Surjective (jet 5) := by
  classical
  have expand : ∀ z : J, z.fst • basisJ 0 + z.snd.1 • basisJ 1 + z.snd.2 • basisJ 2 = z :=
    by decide +kernel
  intro v
  let f (p : P) : I 5 → K :=
    (v p).fst • witness p 0 + (v p).snd.1 • witness p 1 + (v p).snd.2 • witness p 2
  refine ⟨∑ p : P, f p, ?_⟩; funext p; rw [map_sum, Finset.sum_apply, sum_eq_single p]
  · simp only [f, map_add, map_smul, Pi.add_apply, Pi.smul_apply, imCols, ite_true,
      expand]
  · intro b _ n; simp [f, imCols, n.symm, Pi.smul_apply]
  · simp

private lemma onto {d : ℕ} (h : 5 ≤ d) : Function.Surjective (jet d) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  induction i with
  | zero => exact five
  | succ i ih => exact step (ih (by omega))

private lemma lower {d : ℕ} (h : Function.Injective (jet (d + 1))) :
    Function.Injective (jet d) := by
  intro f g e
  let lift (v : I d → K) : I (d + 1) → K := ∑ i : I d, Pi.single (shift d 0 i) (v i)
  have rule (v : I d → K) (p : P) : jet (d + 1) (lift v) p = jet d v p * coord p 0 := by
    dsimp only [lift]; rw [map_sum, Finset.sum_apply]
    change _ = (∑ u : I d, v u • col d u p) * coord p 0; rw [sum_mul]
    apply sum_congr rfl; intro u _
    change
      (∑ t : I (d + 1),
          (Pi.single (M := fun _ : I (d + 1) => K) (shift d 0 u) (v u)) t •
            col (d + 1) t p) =
        _
    rw [sum_eq_single (shift d 0 u)]
    · rw [Pi.single_eq_same, shiftCol]
      exact (by decide +kernel : ∀ c : K, ∀ a b : J, c • (a * b) = (c • a) * b) _ _ _
    · intro b _ n; rw [Pi.single_eq_of_ne n, zero_smul]
    · simp
  have z : lift f = lift g := h (by funext p; rw [rule, rule, e])
  have inj : Function.Injective (shift d 0) := by
    rintro ⟨a, b⟩ ⟨c, j⟩ eq
    have aa := congrArg (fun i : I (d + 1) => i.1.val) eq
    have bb := congrArg (fun i : I (d + 1) => i.2.val) eq; dsimp [shift] at aa bb
    obtain rfl : a = c := Fin.ext (by omega); obtain rfl : b = j := Fin.ext (by omega)
    rfl
  have back (v : I d → K) (u : I d) : lift v (shift d 0 u) = v u := by
    dsimp only [lift]; rw [Finset.sum_apply, sum_eq_single u, Pi.single_eq_same]
    · intro b _ n; exact Pi.single_eq_of_ne (fun e => n (inj e.symm)) _
    · simp
  funext u; rw [← back f u, ← back g u, z]

private lemma codSize : Fintype.card (P → J) = 2 ^ 21 := by
  rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card J = 8 by
  decide +kernel]
  decide

private lemma inj5 : Function.Injective (jet 5) :=
  (Fintype.bijective_iff_surjective_and_card (jet 5)).mpr
      ⟨five, by rw [codSize, Fintype.card_fun, cardI]; decide⟩ |>.1

private def nonSing (j : ℕ) (v : P → J) : Prop :=
  (∀ p : P, v p ≠ 0) ∧ ((univ : Finset P).filter fun p => (v p).fst = 0).card = j

private instance instRationalJets (j : ℕ) (v : P → J) : Decidable (nonSing j v) := by
  unfold nonSing; infer_instance

private def target (j : ℕ) : Finset (P → J) :=
  univ.filter (nonSing j)

private def locus (v : P → J) : Finset P :=
  univ.filter fun p => (v p).fst = 0

private def bucket (on : Bool) : Finset J :=
  univ.filter fun x => x ≠ 0 ∧ ((x.fst = 0) ↔ on = true)

private lemma targetSize (j : ℕ) :
    (target j).card = (7 : ℕ).choose j * 3 ^ j * 4 ^ (7 - j) := by
  classical
  let T : Finset (Finset P) := univ.powersetCard j
  have img : Set.MapsTo locus (↑(target j)) (↑T) := fun x hx =>
    mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2.2⟩
  rw [card_eq_sum_card_fiberwise img]
  have c : ∀ b : Bool, (bucket b).card = if b then 3 else 4 := by decide +kernel
  have inner (s : Finset P) (hs : s ∈ T) :
    ((target j).filter fun v => locus v = s).card = 3 ^ j * 4 ^ (7 - j) := by
    have card : s.card = j := (mem_powersetCard.mp hs).2
    have eq :
      (target j).filter (fun v => locus v = s) =
        Fintype.piFinset (fun p : P => bucket (decide (p ∈ s))) := by
      ext v
      simp only [target, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, bucket,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨n, _⟩, l⟩ p; exact ⟨n p, by rw [← l]; simp [locus]⟩
      · intro h; have l : locus v = s := by ext p; simpa [locus] using (h p).2
        exact ⟨⟨fun p => (h p).1, (congrArg Finset.card l).trans card⟩, l⟩
    rw [eq, Fintype.card_piFinset]; simp only [c, decide_eq_true_eq]
    rw [← Finset.prod_filter_mul_prod_filter_not (s := univ) (p := fun i : P => i ∈ s)]
    have e1 : ∀ x ∈ (univ.filter (fun i : P => i ∈ s)), (if x ∈ s then 3 else 4) = 3 :=
      fun x h => by simp [(mem_filter.mp h).2]
    have e2 : ∀ x ∈ (univ.filter (fun i : P => i ∉ s)), (if x ∈ s then 3 else 4) = 4 :=
      fun x h => by simp [(mem_filter.mp h).2]
    rw [prod_congr rfl e1, prod_congr rfl e2]
    simp only [prod_const, filter_mem_eq_inter, univ_inter]
    rw [show univ.filter (fun i : P => i ∉ s) = sᶜ by
    ext i; simp]
    rw [Finset.card_compl, card]; rfl
  rw [sum_congr rfl inner, sum_const, smul_eq_mul]
  simp [T, Finset.card_powersetCard, Fintype.card_fin, mul_assoc]

private lemma cell {d : ℕ} (h : 5 ≤ d) (v : P → J) :
    ((univ : Finset (I d → K)).filter fun f => jet d f = v).card =
      2 ^ ((d + 2).choose 2 - 21) := by
  classical
  have sur := onto h
  have same (y : P → J) :
    ((univ : Finset (I d → K)).filter fun f => jet d f = y).card = Nat.card (jet d).ker := by
    obtain ⟨a, ha⟩ := sur y
    let e : { f : I d → K // jet d f = y } ≃ (jet d).ker :=
      {
        toFun := fun f =>
          ⟨f.val - a, by rw [LinearMap.mem_ker, map_sub, f.property, ha, sub_self]⟩,
        invFun := fun f =>
          ⟨f.val + a, by rw [map_add, LinearMap.mem_ker.mp f.property, ha, zero_add]⟩,
        left_inv := fun f => Subtype.ext (sub_add_cancel ..),
        right_inv := fun f => Subtype.ext (add_sub_cancel_right ..) }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact Nat.card_congr e
  have total :=
    card_eq_sum_card_fiberwise (f := jet d) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)
  rw [sum_congr rfl (fun y _ => same y), sum_const, card_univ, card_univ, smul_eq_mul,
    codSize, Fintype.card_fun, cardI, show Fintype.card K = 2 by decide] at total
  have low : 21 ≤ (d + 2).choose 2 := by
    calc
      21 = Nat.choose 7 2 := by decide
      _ ≤ _ := Nat.choose_le_choose _ (by omega)
  rw [same]; apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ 21 by decide)
  rw [← total, ← pow_add, Nat.add_sub_of_le low]

private lemma high {d : ℕ} (h : 5 ≤ d) (j : ℕ) :
    ((univ : Finset (I d → K)).filter fun f => nonSing j (jet d f)).card =
      2 ^ ((d + 2).choose 2 - 21) * ((7 : ℕ).choose j * 3 ^ j * 4 ^ (7 - j)) := by
  classical
    have e :=
    sum_fiberwise_eq_sum_filter (univ : Finset (I d → K)) (target j) (jet d)
      (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at e
  rw [sum_congr rfl (fun y _ => cell h y), sum_const, smul_eq_mul, targetSize,
    mul_comm] at e
  convert e.symm using 2; ext x; simp [target]

private def ind : Fin 15 → I 4 :=
  ![⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨3, by decide⟩⟩,
    ⟨⟨0, by decide⟩, ⟨4, by decide⟩⟩, ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩,
    ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩,
    ⟨⟨1, by decide⟩, ⟨3, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩,
    ⟨⟨2, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩,
    ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨4, by decide⟩, ⟨0, by decide⟩⟩]

private def masks : Fin 15 → ℕ :=
  ![266305, 1843524, 262208, 1966432, 294984, 1331330, 794752, 1441920, 884880, 266240,
    1974272, 294912, 1464320, 893952, 299520]

private lemma monFour : ∀ i : Fin 15, ∀ p : P, col 4 (ind i) p = unpack (masks i) p := by
  decide +kernel

private noncomputable def listInd : Fin 15 ≃ I 4 :=
  Equiv.ofBijective ind
    ((Fintype.bijective_iff_injective_and_card ind).mpr
      ⟨by decide +kernel, by rw [Fintype.card_fin, cardI]; decide⟩)

private def one (j z : ℕ) : ℕ :=
  if
      (∀ p : P,
          z.testBit (3 * p.val) = true ∨
            z.testBit (3 * p.val + 1) = true ∨ z.testBit (3 * p.val + 2) = true) ∧
        ((univ : Finset P).filter fun p => z.testBit (3 * p.val) = false).card = j then
    1
  else 0

private lemma oneEq (j z : ℕ) : one j z = if nonSing j (unpack z) then 1 else 0 := by
  have code (a b c : Bool) :
    (⟨(if a then 1 else 0), (if b then 1 else 0), (if c then 1 else 0)⟩ : J) ≠ 0 ↔
      a = true ∨ b = true ∨ c = true :=
    by cases a <;> cases b <;> cases c <;> decide +kernel
  have cond (p : P) :
    unpack z p ≠ 0 ↔
      z.testBit (3 * p.val) = true ∨
        z.testBit (3 * p.val + 1) = true ∨ z.testBit (3 * p.val + 2) = true :=
    code _ _ _
  have c (p : P) : (unpack z p).fst = 0 ↔ z.testBit (3 * p.val) = false := by
    change bits z (3 * p.val) = 0 ↔ _; unfold bits; cases z.testBit (3 * p.val) <;> decide
  simp only [one, nonSing, cond, c]

private def alive (z i : ℕ) : Bool :=
  z.testBit i || z.testBit (i + 1) || z.testBit (i + 2)

private def wbit (z i : ℕ) : ℕ :=
  if z.testBit i then 0 else 1

private def scan (n z : ℕ) : Option ℕ :=
  match n with
  | 0 => some 0
  | n + 1 => if alive z 0 then (scan n (z >>> 3)).map (wbit z 0 + ·) else none

private def amount (n z : ℕ) : ℕ :=
  ∑ i : Fin n, wbit z (3 * i.val)

private lemma scanSpec (n z : ℕ) :
    scan n z =
      if (∀ i : Fin n, alive z (3 * i.val) = true) then some (amount n z) else none := by
  induction n generalizing z with
  | zero => simp [scan, amount]
  | succ n
    ih =>
    have shift (i : Fin n) : alive (z >>> 3) (3 * i.val) = alive z (3 * i.succ.val) := by
      unfold alive
      simp only [Nat.testBit_shiftRight, Fin.val_succ, Nat.mul_add, Nat.mul_one]
      simp only [Nat.add_left_comm, Nat.add_comm]
    have wt (i : Fin n) : wbit (z >>> 3) (3 * i.val) = wbit z (3 * i.succ.val) := by
      unfold wbit
      simp only [Nat.testBit_shiftRight, Fin.val_succ, Nat.mul_add, Nat.mul_one,
        Nat.add_comm 3]
    have eq : amount (n + 1) z = wbit z 0 + amount n (z >>> 3) := by
      unfold amount
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, mul_zero, wt]
    rw [scan, ih, eq]; simp only [Fin.forall_fin_succ, Fin.val_zero, mul_zero, shift]
    split_ifs <;> simp_all

private def fast (j z : ℕ) : ℕ :=
  if scan 7 z = some j then 1 else 0

private lemma fastEq (j z : ℕ) : fast j z = one j z := by
  have w :
    amount 7 z = ((univ : Finset P).filter fun p => z.testBit (3 * p.val) = false).card := by
    rw [card_filter]; apply sum_congr rfl; intro p _; unfold wbit
    cases z.testBit (3 * p.val) <;> rfl
  unfold fast one; rw [scanSpec, w]; simp only [alive, Bool.or_eq_true, or_assoc]
  split_ifs <;> simp_all

private def walk : (n : ℕ) → (Fin n → ℕ) → ℕ → ℕ → ℕ
  | 0, _, z, j => fast j z
  | n + 1, M, z, j =>
    walk n (fun i => M i.succ) z j + walk n (fun i => M i.succ) (z ^^^ M 0) j

private def combine {n : ℕ} (M : Fin n → ℕ) (v : Fin n → K) : P → J :=
  ∑ i : Fin n, v i • unpack (M i)

private lemma consCombine {n : ℕ} (M : Fin (n + 1) → ℕ) (a : K) (v : Fin n → K) :
    combine M (Fin.cons a v) = a • unpack (M 0) + combine (fun i => M i.succ) v := by
  unfold combine; rw [Fin.sum_univ_succ]; rfl

private lemma twoSum {n : ℕ} (W : (Fin (n + 1) → K) → ℕ) :
    (∑ v : Fin (n + 1) → K, W v) =
      (∑ v : Fin n → K, W (Fin.cons 0 v)) + (∑ v : Fin n → K, W (Fin.cons 1 v)) := by
  calc
    _ = ∑ b : K × (Fin n → K), W ((Fin.consEquiv (fun _ : Fin (n + 1) => K)) b) :=
      ((Fin.consEquiv _).sum_comp W).symm
    _ = ∑ a : K, ∑ v : Fin n → K, W (Fin.cons a v) := (Fintype.sum_prod_type _)
    _ = _ := Fin.sum_univ_two _

private lemma walkEq (n : ℕ) (M : Fin n → ℕ) (z j : ℕ) :
    walk n M z j =
      ∑ v : Fin n → K,
        if nonSing j (unpack z + ∑ i : Fin n, v i • unpack (M i)) then 1 else 0 := by
  let W (g : P → J) : ℕ := if nonSing j g then 1 else 0
  change _ = ∑ v : Fin n → K, W (unpack z + combine M v)
  induction n generalizing z with
  | zero => simp [walk, fastEq, oneEq, combine, W]
  | succ n ih =>
    let M' (i : Fin n) : ℕ := M i.succ
    calc
      _ = walk n M' z j + walk n M' (z ^^^ M 0) j := rfl
      _ =
          (∑ v : Fin n → K, W (unpack z + combine M' v)) +
            (∑ v : Fin n → K, W (unpack (z ^^^ M 0) + combine M' v)) :=
        (congrArg₂ (· + ·) (ih M' z) (ih M' (z ^^^ M 0)))
      _ =
          (∑ v : Fin n → K, W (unpack z + combine M (Fin.cons 0 v))) +
            (∑ v : Fin n → K, W (unpack z + combine M (Fin.cons 1 v))) := by
        simp only [consCombine, zero_smul, one_smul, zero_add, unpackXor, add_assoc]
        rfl
      _ = _ := (twoSum (fun v => W (unpack z + combine M v))).symm

private lemma enum4 (j : ℕ) :
    ((univ : Finset (I 4 → K)).filter fun f => nonSing j (jet 4 f)).card =
      walk 15 masks 0 j := by
  rw [walkEq, card_filter]
  let e : (Fin 15 → K) ≃ (I 4 → K) := listInd.arrowCongr (Equiv.refl K); symm
  apply Fintype.sum_equiv e; intro f
  have z : unpack 0 = 0 := by
    funext p
    exact (by decide +kernel : ∀ p : P, unpack 0 p = 0) p
  rw [z, zero_add]
  have eq : (∑ i : Fin 15, f i • unpack (masks i)) = jet 4 (e f) := by
    funext p
    rw [Finset.sum_apply]; change _ = ∑ u : I 4, (e f) u • col 4 u p
    apply Fintype.sum_equiv listInd; intro i
    change f i • unpack (masks i) p = f (listInd.symm (listInd i)) • col 4 (ind i) p
    rw [Equiv.symm_apply_apply, monFour]
  rw [eq]

private def fourCounts : Fin 8 → ℕ :=
  ![256, 1344, 3024, 3752, 2751, 1176, 266, 24]

private def packed (n : ℕ) (M : Fin n → ℕ) (z : ℕ) : ℕ :=
  match n with
  | 0 =>
    match scan 7 z with
    | some k => if k < 8 then 65536 ^ k else 0
    | none => 0
  | n + 1 => packed n (fun i => M i.succ) z + packed n (fun i => M i.succ) (z ^^^ M 0)

private lemma packing (n : ℕ) (M : Fin n → ℕ) (z : ℕ) :
    packed n M z = ∑ i : Fin 8, 65536 ^ i.val * walk n M z i.val := by
  induction n generalizing z with
  | zero =>
    rw [packed]; simp only [walk, fast]
    cases eq : scan 7 z with
    | none => simp
    | some k =>
      by_cases h : k < 8
      · simp only [h, ite_true, Option.some.injEq]
        rw [sum_eq_single (⟨k, h⟩ : Fin 8)]
        · simp
        · intro i _ ne; have z : k ≠ i.val := fun e => ne (Fin.ext e.symm); simp [z]
        · simp
      · have e (i : Fin 8) : k ≠ i.val := by have := i.isLt; omega
        simp [h, e]
  | succ n ih =>
    rw [packed, ih, ih, ← sum_add_distrib]; apply sum_congr rfl; intro i _
    rw [walk, mul_add]

private lemma bounded (n : ℕ) (M : Fin n → ℕ) (z j : ℕ) : walk n M z j ≤ 2 ^ n := by
  induction n generalizing z with
  | zero => simp only [walk, fast, pow_zero]; split_ifs <;> omega
  | succ n ih =>
    rw [walk, pow_succ]; have a := ih (fun i => M i.succ) z
    have b := ih (fun i => M i.succ) (z ^^^ M 0); omega

private lemma digits (n : ℕ) (a b : Fin n → ℕ) (ha : ∀ i, a i < 65536)
    (hb : ∀ i, b i < 65536)
    (e : (∑ i : Fin n, 65536 ^ i.val * a i) = ∑ i : Fin n, 65536 ^ i.val * b i) : a = b := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n
    ih =>
    rw [Fin.sum_univ_succ,
      Fin.sum_univ_succ (f := fun i : Fin (n + 1) => 65536 ^ i.val * b i)] at e
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ] at e
    have r (f : Fin (n + 1) → ℕ) :
      (∑ i : Fin n, 65536 ^ i.val * 65536 * f i.succ) =
        65536 * ∑ i : Fin n, 65536 ^ i.val * f i.succ :=
      by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [r, r] at e; have az := ha 0; have bz := hb 0; have z : a 0 = b 0 := by omega
    have t :=
      ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
        (by omega)
    funext i; exact Fin.cases z (fun i => congrFun t i) i

private lemma concrete : ∀ i : Fin 8, walk 15 masks 0 i.val = fourCounts i := by
  have p : packed 15 masks 0 = 124636200717812169314389579710595328 := by decide +kernel
  have k :
    (∑ i : Fin 8, 65536 ^ i.val * fourCounts i) = 124636200717812169314389579710595328 :=
    by decide +kernel
  have small (i : Fin 8) : walk 15 masks 0 i.val < 65536 :=
    lt_of_le_of_lt (bounded ..) (by decide : 2 ^ 15 < 65536)
  have h :=
    digits 8 (fun i => walk 15 masks 0 i.val) fourCounts small (by decide +kernel)
      ((packing ..).symm.trans (p.trans k.symm))
  exact congrFun h

private lemma threshold (d : ℕ) : Function.Surjective (jet d) ↔ 5 ≤ d := by
  refine ⟨?_, onto⟩; intro sur; by_contra! lt
  have h := Fintype.card_le_of_surjective _ sur
  rw [codSize, Fintype.card_fun, cardI, show Fintype.card K = 2 by decide] at h
  interval_cases d <;> norm_num [Nat.choose] at h

private def tally (d j : ℕ) : ℕ :=
  ((univ : Finset (I d → K)).filter fun f => nonSing j (jet d f)).card

private lemma allGood (d : ℕ) :
    ((univ : Finset (I d → K)).filter fun f => ∀ p : P, jet d f p ≠ 0).card =
      ∑ j : Fin 8, tally d j.val := by
  let G : Finset (I d → K) := univ.filter fun f => ∀ p : P, jet d f p ≠ 0
  let ix (f : I d → K) : Fin 8 :=
    ⟨(locus (jet d f)).card, by
      have h := (locus (jet d f)).card_le_univ
      change _ ≤ 7 at h; omega⟩
  have e :=
    Finset.card_eq_sum_card_fiberwise (s := G) (t := univ) (f := ix)
      (fun _ _ => mem_univ _)
  change G.card = _; rw [e]; apply sum_congr rfl; intro j _
  unfold tally; dsimp only [G]; rw [filter_filter]; apply congrArg Finset.card
  apply filter_congr; intro f _
  change
    ((∀ p : P, jet d f p ≠ 0) ∧ ix f = j) ↔
      (∀ p : P, jet d f p ≠ 0) ∧ (locus (jet d f)).card = j.val
  exact and_congr_right (fun _ => Fin.ext_iff)

private def totalGood (d : ℕ) : ℕ :=
  ((univ : Finset (I d → K)).filter fun f => ∀ p : P, jet d f p ≠ 0).card

private lemma countFour (j : Fin 8) : tally 4 j.val = fourCounts j :=
  (enum4 j.val).trans (concrete j)

private lemma totalFour : totalGood 4 = 12593 := by
  calc
    totalGood 4 = ∑ j : Fin 8, tally 4 j.val := allGood 4
    _ = ∑ j : Fin 8, fourCounts j := (sum_congr rfl (fun j _ => countFour j))
    _ = 12593 := by decide +kernel

private lemma totalFive : totalGood 5 = 823543 := by
  calc
    totalGood 5 = ∑ j : Fin 8, tally 5 j.val := allGood 5
    _ = ∑ j : Fin 8, ((7 : ℕ).choose j.val * 3 ^ j.val * 4 ^ (7 - j.val)) := by
      apply sum_congr rfl; intro j _; have h := high (d := 5) (by decide) j.val
      change tally 5 j.val = _ at h
      simpa only [show ((5 : ℕ) + 2).choose 2 - 21 = 0 by decide, pow_zero, one_mul] using
        h
    _ = 823543 := by decide +kernel

/-- **Rational first jets of ternary forms over the field of two elements.**
For homogeneous degree-$d$ forms in $X,Y,Z$ over $\mathbf F_2$, take the
seven nonzero coordinate vectors as representatives of the rational points
of the projective plane. Set the first nonzero coordinate to one. The
constant and two linear Taylor coefficients in the remaining coordinates
form the first jet. A rational point on the curve is singular exactly when
all three coefficients vanish.

The joint evaluation has ranks $10,15,21$ in degrees $3,4,5$. Degree five
is the first degree in which every choice of the seven jets occurs. Among
the $32768$ quartic forms, the counts with no rational singularity and
exactly $j=0,1,2,3,4,5,6,7$ rational points are respectively
$256,1344,3024,3752,2751,1176,266,24$, for a total of $12593$.
For $d\ge5$ the count for $0\le j\le7$ is
$2^{\binom{d+2}{2}-21}\binom{7}{j}3^j4^{7-j}$. At each point three jets
give a smooth zero and four do not vanish. Thus $823543$ of the $2097152$
quintics have no rational singularity. Nothing here tests smoothness at
closed points of higher degree.

Source: B. Poonen, [Selmer group heuristics and sieves](https://swc-math.github.io/aws/2014/2014PoonenNotes.pdf#page=5),
§6, especially §6.1, pp. 4–6. The notes describe the local first-order sieve.
The finite threshold and quartic counts are derived here. -/
public theorem rational_first_jet_densities_for_ternary_forms_over_two :
    let K := ZMod 2
    let J := TrivSqZeroExt K (K × K)
    let P := Fin 7
    let I (d : ℕ) := Σ a : Fin (d + 1), Fin (d - a.val + 1)
    let coords : P → Fin 3 → K :=
      ![![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0],
        ![1, 1, 1]]
    let ch : P → Fin 3 := ![2, 1, 1, 0, 0, 0, 0]
    let X (p : P) (i : Fin 3) : J :=
      ⟨coords p i,
        if i = ch p then (0, 0)
        else if i.val = (if ch p = 0 then 1 else 0) then (1, 0) else (0, 1)⟩
    let E (d : ℕ) (f : I d → K) (p : P) : J :=
      ∑ u : I d,
        f u • (X p 0 ^ u.1.val * X p 1 ^ u.2.val * X p 2 ^ (d - u.1.val - u.2.val))
    let nz (v : J) : Prop := v.fst ≠ 0 ∨ v.snd.1 ≠ 0 ∨ v.snd.2 ≠ 0
    let N (d j : ℕ) :=
      ((univ : Finset (I d → K)).filter fun f =>
          (∀ p : P, nz (E d f p)) ∧
            ((univ : Finset P).filter fun p => (E d f p).fst = 0).card = j).card
    let A (d : ℕ) :=
      ((univ : Finset (I d → K)).filter fun f => ∀ p : P, nz (E d f p)).card
    (∀ d : ℕ, Function.Surjective (E d) ↔ 5 ≤ d) ∧
      Function.Injective (E 3) ∧
        Function.Injective (E 4) ∧
          Function.Bijective (E 5) ∧
            Fintype.card (I 3) = 10 ∧
              Fintype.card (I 4) = 15 ∧
                Fintype.card (I 5) = 21 ∧
                  (∀ j : Fin 8,
                      N 4 j.val = ![256, 1344, 3024, 3752, 2751, 1176, 266, 24] j) ∧
                    (∀ d : ℕ,
                        5 ≤ d →
                          ∀ j : ℕ,
                            N d j =
                              2 ^ ((d + 2).choose 2 - 21) *
                                ((7 : ℕ).choose j * 3 ^ j * 4 ^ (7 - j))) ∧
                      A 4 = 12593 ∧ A 5 = 823543 := by
  intro K J P I coords ch X E nz N A
  have pred (v : TernaryFirstJet.J) : nz v ↔ v ≠ 0 := by
    change (v.fst ≠ 0 ∨ v.snd.1 ≠ 0 ∨ v.snd.2 ≠ 0) ↔ v ≠ 0; revert v; decide +kernel
  have sameN (d j : ℕ) : N d j = tally d j := by
    dsimp only [N, tally]
    apply congrArg Finset.card; apply filter_congr; intro f _; simp only [pred]; rfl
  have sameA (d : ℕ) : A d = totalGood d := by
    dsimp only [A, totalGood]
    apply congrArg Finset.card; apply filter_congr; intro f _; simp only [pred]; rfl
  refine
    ⟨threshold, lower (d := 3) (lower (d := 4) inj5), lower (d := 4) inj5, ⟨inj5, five⟩,
      ?_, ?_, ?_, ?_, ?_, (sameA 4).trans totalFour, (sameA 5).trans totalFive⟩
  · exact (cardI 3).trans (by decide)
  · exact (cardI 4).trans (by decide)
  · exact (cardI 5).trans (by decide)
  · intro j; exact (sameN 4 j.val).trans (countFour j)
  · intro d h j; exact (sameN d j).trans (high h j)


end TernaryFirstJet
