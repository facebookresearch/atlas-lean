/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib

/-! # Multiplicities of top-degree factors of smooth polynomials -/
namespace MetaMathlibExt
namespace SmoothPolynomial
noncomputable section
open Polynomial UniqueFactorizationMonoid Finset
variable {F : Type*} [Field F] [DecidableEq F] [Finite F]
private abbrev P :=
  F[X]

private def admiss (m : ℕ) (g : P (F := F)) :=
  g.Monic ∧ Irreducible g ∧ g.natDegree ≤ m

private def weight (v : Multiset (P (F := F))) :=
  (v.map natDegree).sum

private def bags (n m : ℕ) :=
  { v : Multiset (P (F := F)) // weight v = n ∧ ∀ g ∈ v, admiss m g }

private def smooth (n m : ℕ) :=
  { f : P (F := F) // f.Monic ∧ f.natDegree = n ∧ ∀ g ∈ normalizedFactors f, g.natDegree ≤ m }

private abbrev I (m : ℕ) :=
  { g : P (F := F) // g.Monic ∧ Irreducible g ∧ g.natDegree = m }

private def top (m : ℕ) (v : Multiset (P (F := F))) :=
  v.filter (fun g ↦ g.natDegree = m)

private def rem (m : ℕ) (v : Multiset (P (F := F))) :=
  v.filter (fun g ↦ ¬g.natDegree = m)

omit [Finite F] in
private lemma monicFact (f : P (F := F)) {g : P (F := F)} (H : g ∈ normalizedFactors f) :
    g.Monic := by
  rw [← normalize_normalized_factor g H];
  exact monic_normalize (irreducible_of_normalized_factor g H).ne_zero

omit [DecidableEq F] [Finite F] in
private lemma prodM {v : Multiset (P (F := F))} (H : ∀ g ∈ v, g.Monic) : v.prod.Monic :=
  Multiset.prod_induction Monic v (fun _ _ ↦ Monic.mul) monic_one H

omit [DecidableEq F] [Finite F] in
private lemma prodD {v : Multiset (P (F := F))} (H : ∀ g ∈ v, g.Monic) :
    v.prod.natDegree = weight v :=
  natDegree_multiset_prod v (fun Z ↦ (H 0 Z).ne_zero rfl)

omit [Finite F] in
private lemma factorsProd {v : Multiset (P (F := F))} (H : ∀ g ∈ v, g.Monic ∧ Irreducible g) :
    normalizedFactors v.prod = v := by
  induction v using Multiset.induction_on with
  | empty => simp
  | cons a v ih =>
    have A := H a (Multiset.mem_cons_self ..)
    have B : ∀ g ∈ v, g.Monic ∧ Irreducible g := fun g G ↦ H g (Multiset.mem_cons_of_mem G);
    rw [Multiset.prod_cons,
      normalizedFactors_mul A.1.ne_zero (prodM (fun g G ↦ (B g G).1)).ne_zero,
      normalizedFactors_irreducible A.2, A.1.normalize_eq_self, ih B, Multiset.singleton_add]

omit [Finite F] in
private lemma prodFactors {f : P (F := F)} (M : f.Monic) : (normalizedFactors f).prod = f :=
  eq_of_monic_of_associated (prodM (fun _ ↦ monicFact f)) M (prod_normalizedFactors M.ne_zero)

private def equivB (n m : ℕ) : smooth (F := F) n m ≃ bags (F := F) n m
    where
  toFun
    f :=
    ⟨normalizedFactors f.val, by
      rw [← prodD (fun _ ↦ monicFact f.val), prodFactors f.prop.1];
      exact f.prop.2.1, fun g G ↦
      ⟨monicFact _ G, irreducible_of_normalized_factor _ G, f.prop.2.2 g G⟩⟩
  invFun
    v :=
    ⟨v.val.prod, prodM (fun g G ↦ (v.prop.2 g G).1),
      (prodD (fun g G ↦ (v.prop.2 g G).1)).trans v.prop.1, by
      rw [factorsProd (fun g G ↦ ⟨(v.prop.2 g G).1, (v.prop.2 g G).2.1⟩)];
      exact fun g G ↦ (v.prop.2 g G).2.2⟩
  left_inv f := Subtype.ext (prodFactors f.prop.1)
  right_inv v := Subtype.ext (factorsProd (fun g G ↦ ⟨(v.prop.2 g G).1, (v.prop.2 g G).2.1⟩))

private instance finiteSmooth (n m : ℕ) : Finite (smooth (F := F) n m) :=
  Finite.of_injective
    (fun f ↦
      ((monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv)
        ⟨f.val, f.prop.1, f.prop.2.1⟩)
    (by
      intro f g h; apply Subtype.ext;
      exact
        congrArg (fun z : { p : P (F := F) // p.Monic ∧ p.natDegree = n } ↦ z.val)
          (((monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv).injective h))

private instance finiteBags {K : Type*} [Field K] [Finite K] (n m : ℕ) :
    Finite (bags (F := K) n m) := by
  classical
  exact Finite.of_equiv _ (equivB n m)

private instance finiteI (m : ℕ) : Finite (I (F := F) m) :=
  Finite.of_injective
    (fun g ↦
      ((monicEquivDegreeLT m).trans (degreeLTEquiv F m).toEquiv)
        ⟨g.val, g.prop.1, g.prop.2.2⟩)
    (by
      intro f g h;
      exact
        Subtype.ext
          (congrArg (fun z : { p : P (F := F) // p.Monic ∧ p.natDegree = m } ↦ z.val)
            (((monicEquivDegreeLT m).trans (degreeLTEquiv F m).toEquiv).injective h)))

private def liftBag {α : Type*} {q : α → Prop} (S : Multiset α) (H : ∀ a ∈ S, q a) :
    Multiset (Subtype q) :=
  S.attach.map (fun x ↦ ⟨x.val, H _ x.prop⟩)

private lemma lowerLift {α : Type*} {q : α → Prop} (S : Multiset α) (H : ∀ a ∈ S, q a) :
    (liftBag S H).map Subtype.val = S := by simp [liftBag, Multiset.map_map]

private lemma liftCard {α : Type*} {q : α → Prop} (S : Multiset α) (H : ∀ a ∈ S, q a) :
    (liftBag S H).card = S.card := by simp [liftBag]

private lemma distinctLift {α : Type*} [DecidableEq α] {q : α → Prop} (S : Multiset α)
    (H : ∀ a ∈ S, q a) : (liftBag S H).toFinset.card = S.toFinset.card := by
  have h := congrArg (fun v : Multiset α ↦ v.toFinset.card) (lowerLift S H);
  simpa [Multiset.toFinset_map, Finset.card_image_of_injective _ Subtype.val_injective] using
    h

private def occ {α : Type*} [DecidableEq α] (j s : ℕ) :=
  { v : Multiset α // v.card = j ∧ v.toFinset.card = s }

private def desc {α : Type*} [DecidableEq α] (j s : ℕ) :=
  (T : { T : Finset α // T.card = s }) × Sym (↥T.val) (j - s)

private def occEquiv {α : Type*} [DecidableEq α] {j s : ℕ} (H : s ≤ j) :
    occ (α := α) j s ≃ desc (α := α) j s := by
  classical
  let f (v : occ (α := α) j s) : desc (α := α) j s := by
    let T := v.val.toFinset;
    have L : T.val ≤ v.val := Multiset.dedup_le _; let a := v.val - T.val;
    have inc : ∀ x ∈ a, x ∈ T := fun _ h ↦
      Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.sub_le_self ..) h);
    exact
      ⟨⟨T, v.prop.2⟩,
        ⟨liftBag a inc, by
          rw [liftCard, Multiset.card_sub L, v.prop.1];
          exact congrArg (j - ·) v.prop.2⟩⟩
  let g (u : desc (α := α) j s) : occ (α := α) j s := by
    let b : Multiset α := (u.2 : Multiset ↥u.1.val).map Subtype.val;
    have K : (b + u.1.val.val).toFinset = u.1.val := by
      ext a;
      simp only [Multiset.mem_toFinset, Multiset.mem_add, Finset.mem_val,
        or_iff_right_iff_imp];
      intro ha; obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ha; exact x.prop
    exact
      ⟨b + u.1.val.val, by
        rw [Multiset.card_add, Multiset.card_map, Sym.card_coe,
          show u.1.val.val.card = s from u.1.prop, Nat.sub_add_cancel H],
        by rw [K, u.1.prop]⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro v; apply Subtype.ext;
    change
      (liftBag (v.val - v.val.toFinset.val)
                (fun _ h ↦
                  Multiset.mem_toFinset.mpr
                    (Multiset.mem_of_le (Multiset.sub_le_self ..) h))).map
            Subtype.val +
          v.val.toFinset.val =
        _;
    rw [lowerLift]; exact Multiset.sub_add_cancel (Multiset.dedup_le _)
  · rintro ⟨⟨T, ht⟩, u⟩;
    have K : ((g ⟨⟨T, ht⟩, u⟩).val).toFinset = T := by
      change (((u : Multiset ↥T).map Subtype.val) + T.val).toFinset = T; ext a;
      simp only [Multiset.mem_toFinset, Multiset.mem_add, Finset.mem_val,
        or_iff_right_iff_imp];
      intro ha; obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ha; exact x.prop
    have L :
      ∀ (A B : { T : Finset α // T.card = s }) (x : Sym (↥A.val) (j - s))
        (y : Sym (↥B.val) (j - s)),
        A = B →
          (x : Multiset ↥A.val).map Subtype.val = (y : Multiset ↥B.val).map Subtype.val →
            (⟨A, x⟩ : desc j s) = ⟨B, y⟩ :=
      by
      intro A B x y e he; subst B; congr 1; apply Sym.ext;
      exact Multiset.map_injective Subtype.val_injective he
    apply L _ _ _ _ (Subtype.ext K);
    change
      (liftBag ((g ⟨⟨T, ht⟩, u⟩).val - (g ⟨⟨T, ht⟩, u⟩).val.toFinset.val)
              (fun _ h ↦
                Multiset.mem_toFinset.mpr
                  (Multiset.mem_of_le (Multiset.sub_le_self ..) h))).map
          Subtype.val =
        _;
    rw [lowerLift]; change _ + T.val - ((g ⟨⟨T, ht⟩, u⟩).val.toFinset).val = _;
    rw [K, add_tsub_cancel_right]

private lemma occCard {α : Type*} [DecidableEq α] [Finite α] {j s : ℕ} (hs : 0 < s)
    (hj : s ≤ j) :
    Nat.card (occ (α := α) j s) = (Nat.card α).choose s * (j - 1).choose (s - 1) := by
  classical
  let ft : Fintype α := Fintype.ofFinite _; rw [Nat.card_congr (occEquiv hj)]; dsimp [desc];
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma];
  have Q (T : { T : Finset α // T.card = s }) :
    Fintype.card (Sym (↥T.val) (j - s)) = (j - 1).choose (s - 1) := by
    rw [Sym.card_sym_eq_multichoose, Fintype.card_coe, T.prop, Nat.multichoose_eq,
      show s + (j - s) - 1 = j - 1 by omega, ← Nat.choose_symm (show j - s ≤ j - 1 by omega)];
    congr 1; omega
  simp_rw [Q]; simp [Fintype.card_finset_len, Nat.card_eq_fintype_card]

private def strata (n m j s : ℕ) :=
  { v : bags (F := F) n m // (top m v.val).card = j ∧ (top m v.val).toFinset.card = s }

omit [DecidableEq F] [Finite F] in
private lemma splitEq (m : ℕ) (v : Multiset (P (F := F))) : top m v + rem m v = v :=
  Multiset.filter_add_not _ _

omit [DecidableEq F] [Finite F] in
private lemma wAdd (a b : Multiset (P (F := F))) : weight (a + b) = weight a + weight b := by
  simp [weight]

omit [DecidableEq F] [Finite F] in
private lemma wTop (m : ℕ) (v : Multiset (P (F := F))) :
    weight (top m v) = m * (top m v).card := by
  have H : ((top m v).map natDegree) = (top m v).map (Function.const _ m) :=
    Multiset.map_congr rfl (fun _ h ↦ (Multiset.mem_filter.mp h).2)
  rw [weight, H, Multiset.map_const, Multiset.sum_replicate, smul_eq_mul, mul_comm]

omit [DecidableEq F] [Finite F] in
private lemma budget {n m : ℕ} (v : bags (F := F) n m) :
    m * (top m v.val).card + weight (rem m v.val) = n := by
  rw [← wTop, ← wAdd, splitEq, v.prop.1]

private def topI {n m : ℕ} (v : bags (F := F) n m) : Multiset (I (F := F) m) :=
  liftBag (top m v.val)
    (fun a h ↦
      ⟨(v.prop.2 a (Multiset.mem_filter.mp h).1).1,
        (v.prop.2 a (Multiset.mem_filter.mp h).1).2.1, (Multiset.mem_filter.mp h).2⟩)

omit [DecidableEq F] [Finite F] in
private lemma castTop {n m : ℕ} (v : bags (F := F) n m) :
    (topI v).map Subtype.val = top m v.val :=
  lowerLift ..

omit [DecidableEq F] [Finite F] in
private lemma castTopCard {n m : ℕ} (v : bags (F := F) n m) :
    (topI v).card = (top m v.val).card :=
  liftCard ..

omit [Finite F] in
private lemma castTopDist {n m : ℕ} (v : bags (F := F) n m) :
    (topI v).toFinset.card = (top m v.val).toFinset.card :=
  distinctLift ..

omit [DecidableEq F] [Finite F] in
private lemma flatten {m : ℕ} (t : Multiset (I (F := F) m)) (r : Multiset (P (F := F)))
    (L : ∀ g ∈ r, g.natDegree ≠ m) :
    let a := t.map Subtype.val;
    top m (a + r) = a ∧ rem m (a + r) = r := by
  intro a;
  have T : ∀ g ∈ a, g.natDegree = m := by
    intro g M;
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp M; exact x.prop.2.2
  dsimp only [top, rem];
  simp only [Multiset.filter_add, Multiset.filter_eq_self.mpr T, Multiset.filter_eq_nil.mpr L,
    add_zero, Multiset.filter_eq_self.mpr L,
    Multiset.filter_eq_nil.mpr (fun x h ↦ not_not.mpr (T x h)), zero_add];
  trivial

private def strataEquiv {n m j s : ℕ} (M : 0 < m) (J : m * j ≤ n) :
    strata (F := F) n m j s ≃
      occ (α := I (F := F) m) j s × bags (F := F) (n - m * j) (m - 1) := by
  let f (v : strata (F := F) n m j s) :
    occ (α := I (F := F) m) j s × bags (F := F) (n - m * j) (m - 1) := by
    let b := v.val; have G := budget b; rw [show (top m b.val).card = j from v.prop.1] at G
    exact
      (⟨topI b, (castTopCard b).trans v.prop.1, (castTopDist b).trans v.prop.2⟩,
        ⟨rem m b.val, by omega, by
          intro g h; obtain ⟨h, ne⟩ := Multiset.mem_filter.mp h;
          obtain ⟨A, B, C⟩ := b.prop.2 g h; exact ⟨A, B, by omega⟩⟩)
  let g (u : occ (α := I (F := F) m) j s × bags (F := F) (n - m * j) (m - 1)) :
    strata (F := F) n m j s := by
    let a := u.1.val.map Subtype.val; let b := u.2.val;
    have B (x : P (F := F)) (h : x ∈ b) : x.natDegree ≠ m := by
      have H := (u.2.prop.2 x h).2.2; omega
    have T := flatten u.1.val b B
    have W : weight a = m * j := by
      change weight (u.1.val.map Subtype.val) = _;
      rw [← T.1, wTop, T.1]; rw [Multiset.card_map, u.1.prop.1]
    have lower : ∀ x ∈ a + b, admiss m x := by
      intro x h; rcases Multiset.mem_add.mp h with h | h;
      · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h;
        exact ⟨i.prop.1, i.prop.2.1, i.prop.2.2.le⟩
      obtain ⟨A, B, C⟩ := u.2.prop.2 x h; exact ⟨A, B, by omega⟩
    refine ⟨⟨a + b, by rw [wAdd, W, u.2.prop.1, Nat.add_sub_of_le J], lower⟩, ?_, ?_⟩
    · rw [T.1, Multiset.card_map, u.1.prop.1]
    · rw [T.1, Multiset.toFinset_map, Finset.card_image_of_injective _ Subtype.val_injective,
        u.1.prop.2]
  refine ⟨f, g, ?_, ?_⟩
  · intro v; apply Subtype.ext; apply Subtype.ext;
    change (topI v.val).map Subtype.val + rem m v.val.val = v.val.val; rw [castTop, splitEq]
  · intro u;
    have B (x : P (F := F)) (h : x ∈ u.2.val) : x.natDegree ≠ m := by
      have H := (u.2.prop.2 x h).2.2; omega
    have T := flatten u.1.val u.2.val B; apply Prod.ext
    · apply Subtype.ext;
      apply Multiset.map_injective (f := Subtype.val) Subtype.val_injective;
      change (topI (g u).val).map Subtype.val = _; rw [castTop]; exact T.1
    · exact Subtype.ext T.2

private lemma occGeneral {α : Type*} [DecidableEq α] [Finite α] (j s : ℕ) :
    Nat.card (occ (α := α) j s) =
      if j = 0 then (if s = 0 then 1 else 0)
      else if 0 < s ∧ s ≤ j then (Nat.card α).choose s * (j - 1).choose (s - 1) else 0 := by
  classical
  by_cases h : j = 0
  · subst j; rw [ite_eq_left rfl]; by_cases z : s = 0
    · subst s; rw [ite_eq_left rfl]; apply Nat.card_eq_one_iff_unique.mpr;
      exact
        ⟨⟨fun a b ↦
            Subtype.ext
              ((Multiset.card_eq_zero.mp a.prop.1).trans
                (Multiset.card_eq_zero.mp b.prop.1).symm)⟩,
          ⟨⟨0, by simp, by simp⟩⟩⟩
    · rw [ite_eq_right z, Nat.card_eq_zero]; left; constructor; intro a;
      have E := Multiset.card_eq_zero.mp a.prop.1; have Q := a.prop.2; rw [E] at Q; simp at Q;
      exact z Q.symm
  · rw [ite_eq_right h]; by_cases H : 0 < s ∧ s ≤ j
    · rw [ite_eq_left H, occCard H.1 H.2]
    · rw [ite_eq_right H, Nat.card_eq_zero]; left; constructor; intro v; apply H;
      have Z : v.val ≠ 0 := fun V ↦ h (by rw [← v.prop.1, V]; simp);
      have L := Multiset.card_le_card (Multiset.dedup_le v.val); constructor;
      · rw [← v.prop.2];
        exact
          Finset.card_pos.mpr
            (by
              obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero Z;
              exact ⟨x, Multiset.mem_toFinset.mpr hx⟩)
      change v.val.toFinset.card ≤ v.val.card at L;
      exact (le_of_eq v.prop.2.symm).trans (L.trans v.prop.1.le)

private lemma stratumCard (n m j s : ℕ) (M : 0 < m) :
    Nat.card (strata (F := F) n m j s) =
      if m * j ≤ n then
        (if j = 0 then (if s = 0 then 1 else 0)
          else
            if 0 < s ∧ s ≤ j then (Nat.card (I (F := F) m)).choose s * (j - 1).choose (s - 1)
            else 0) *
          Nat.card (smooth (F := F) (n - m * j) (m - 1))
      else 0 := by
  classical
  by_cases J : m * j ≤ n
  · rw [ite_eq_left J, Nat.card_congr (strataEquiv (F := F) (s := s) M J), Nat.card_prod,
      occGeneral, ← Nat.card_congr (equivB (F := F) (n - m * j) (m - 1))]
  · rw [ite_eq_right J, Nat.card_eq_zero]; left; constructor; intro v; have H := budget v.val;
    rw [v.prop.1] at H; omega

private def supportT {n m : ℕ} (v : bags (F := F) n m) :=
  (top m v.val).toFinset

private def inc (n m : ℕ) :=
  (v : bags (F := F) n m) × ↥(supportT v)

omit [DecidableEq F] [Finite F] in
private lemma wCons (a : P (F := F)) (v : Multiset (P (F := F))) :
    weight (a ::ₘ v) = a.natDegree + weight v := by simp [weight]

private def stripEq {n m : ℕ} (N : m ≤ n) :
    inc (F := F) n m ≃ I (F := F) m × bags (F := F) (n - m) m := by
  let f (x : inc (F := F) n m) : I (F := F) m × bags (F := F) (n - m) m := by
    let a := x.2.val; let v := x.1;
    have h : a ∈ top m v.val := Multiset.mem_toFinset.mp x.2.prop;
    obtain ⟨V, D⟩ := Multiset.mem_filter.mp h; have A := v.prop.2 a V;
    have W := congrArg weight (Multiset.cons_erase V); rw [wCons, v.prop.1, D] at W;
    exact
      (⟨a, A.1, A.2.1, D⟩,
        ⟨v.val.erase a, by omega, fun g G ↦
          v.prop.2 g (Multiset.mem_of_le (Multiset.erase_le ..) G)⟩)
  let g (x : I (F := F) m × bags (F := F) (n - m) m) : inc (F := F) n m := by
    let a := x.1;
    let v := x.2;
    let b : bags (F := F) n m :=
      ⟨a.val ::ₘ v.val, by rw [wCons, a.prop.2.2, v.prop.1, Nat.add_sub_of_le N], by
        intro i h; rcases Multiset.mem_cons.mp h with rfl | H
        · exact ⟨a.prop.1, a.prop.2.1, a.prop.2.2.le⟩
        · exact v.prop.2 _ H⟩;
    exact
      ⟨b,
        ⟨a.val,
          Multiset.mem_toFinset.mpr
            (Multiset.mem_filter.mpr ⟨Multiset.mem_cons_self .., a.prop.2.2⟩)⟩⟩
  refine ⟨f, g, ?_, ?_⟩
  · rintro ⟨v, ⟨a, H⟩⟩;
    have T : a ∈ v.val := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp H)).1;
    have K :
      ∀ (v b : bags (F := F) n m) (x : ↥(supportT v)) (y : ↥(supportT b)),
        v = b → x.val = y.val → (⟨v, x⟩ : inc n m) = ⟨b, y⟩ :=
      by rintro v _ x y rfl Z; congr 1; exact Subtype.ext Z
    let y := g (f ⟨v, ⟨a, H⟩⟩);
    exact K y.1 v y.2 ⟨a, H⟩ (Subtype.ext (Multiset.cons_erase T)) rfl
  · intro x; apply Prod.ext; · rfl
    exact Subtype.ext (Multiset.erase_cons_head ..)

private def noneEquiv {n m : ℕ} (M : 0 < m) :
    { v : bags (F := F) n m // (supportT v).card = 0 } ≃ bags (F := F) n (m - 1) := by
  have Z (v : bags (F := F) n m) : (supportT v).card = 0 ↔ ∀ g ∈ v.val, g.natDegree ≠ m := by
    rw [Finset.card_eq_zero]; exact Multiset.toFinset_eq_empty.trans Multiset.filter_eq_nil
  exact
    ⟨fun v ↦
      ⟨v.val.val, v.val.prop.1, fun g G ↦
        ⟨(v.val.prop.2 g G).1, (v.val.prop.2 g G).2.1, by
          have H := (v.val.prop.2 g G).2.2;
          have K := (Z v.val).mp v.prop g G; omega⟩⟩,
      fun v ↦
      ⟨⟨v.val, v.prop.1, fun g G ↦
          ⟨(v.prop.2 g G).1, (v.prop.2 g G).2.1, (v.prop.2 g G).2.2.trans (Nat.sub_le ..)⟩⟩,
        (Z _).mpr (fun g G ↦ by have H := (v.prop.2 g G).2.2; omega)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma equalityTest {n m : ℕ} (M : 0 < m) :
    (∀ v : bags (F := F) n m, (supportT v).card ≤ 1) ↔
      n < 2 * m ∨ Nat.card (I (F := F) m) ≤ 1 := by
  classical
  let ft : Fintype (I (F := F) m) := Fintype.ofFinite _
  constructor
  · contrapose!; rintro ⟨N, K⟩; rw [Nat.card_eq_fintype_card] at K;
    obtain ⟨a, b, ne⟩ := Fintype.one_lt_card_iff.mp K
    let r := Multiset.replicate (n - 2 * m) (X : P (F := F)); let v := a.val ::ₘ b.val ::ₘ r;
    have W : weight v = n := by
      dsimp [v]; rw [wCons, wCons, a.prop.2.2, b.prop.2.2];
      simp [r, weight]; omega
    have A : ∀ g ∈ v, admiss m g := by
      intro g h; rcases Multiset.mem_cons.mp h with rfl | h;
      · exact ⟨a.prop.1, a.prop.2.1, a.prop.2.2.le⟩
      rcases Multiset.mem_cons.mp h with rfl | h;
      · exact ⟨b.prop.1, b.prop.2.1, b.prop.2.2.le⟩
      have e : g = X := (Multiset.eq_of_mem_replicate h); rw [e];
      exact ⟨monic_X, irreducible_X, by rw [natDegree_X]; omega⟩
    use ⟨v, W, A⟩; change 1 < (top m v).toFinset.card; apply Finset.one_lt_card.mpr;
    use a.val; constructor;
    · apply Multiset.mem_toFinset.mpr; apply Multiset.mem_filter.mpr;
      exact ⟨Multiset.mem_cons_self a.val (b.val ::ₘ r), a.prop.2.2⟩
    use b.val; constructor;
    · apply Multiset.mem_toFinset.mpr; apply Multiset.mem_filter.mpr;
      exact ⟨(Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons_self b.val r))), b.prop.2.2⟩
    exact fun h ↦ ne (Subtype.ext h)
  · rintro (N | K) v
    · have H := budget v;
      have L : (supportT v).card ≤ (top m v.val).card :=
        Multiset.card_le_card (Multiset.dedup_le _);
      by_contra! Q; have B := Nat.mul_le_mul_left m (show 2 ≤ (top m v.val).card by omega);
      omega
    · unfold supportT; rw [← castTopDist v]; apply ((topI v).toFinset.card_le_univ).trans;
      simpa [Nat.card_eq_fintype_card] using K

private lemma counted {n m : ℕ} (M : 0 < m) (N : m ≤ n) :
    Nat.card (inc (F := F) n m) =
        Nat.card (I (F := F) m) * Nat.card (smooth (F := F) (n - m) m) ∧
      (Nat.card (inc (F := F) n m) =
          Nat.card (smooth (F := F) n m) - Nat.card (smooth (F := F) n (m - 1)) ↔
        n < 2 * m ∨ Nat.card (I (F := F) m) ≤ 1) := by
  classical
  constructor
  · rw [Nat.card_congr (stripEq (F := F) N), Nat.card_prod,
      Nat.card_congr (equivB (F := F) (n - m) m)]
  · let ft : Fintype (bags (F := F) n m) := Fintype.ofFinite _;
    let k (v : bags (F := F) n m) := (supportT v).card
    have Z :
      Nat.card (smooth (F := F) n (m - 1)) = Nat.card { v : bags (F := F) n m // k v = 0 } :=
      (Nat.card_congr (equivB ..)).trans (Nat.card_congr (noneEquiv M)).symm
    have R :
      Nat.card (smooth (F := F) n m) - Nat.card (smooth (F := F) n (m - 1)) =
        ∑ v : bags (F := F) n m, (if k v ≠ 0 then 1 else 0) :=
      by
      rw [Z, Nat.card_congr (equivB (F := F) n m), Finset.sum_boole];
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_id];
      have C :=
        Finset.card_filter_add_card_filter_not (s := univ)
          (fun v : bags (F := F) n m ↦ k v = 0);
      rw [← Finset.card_univ, ← C, Nat.add_sub_cancel_left]
    have A : Nat.card (inc (F := F) n m) = ∑ v : bags (F := F) n m, k v := by
      unfold inc;
      rw [Nat.card_sigma]; simp [k, Nat.card_eq_fintype_card]
    rw [A, R, eq_comm, Finset.sum_eq_sum_iff_of_le (fun v _ ↦ by split_ifs <;> omega), ←
      equalityTest (F := F) M];
    simp only [forall_const, mem_univ]; apply forall_congr'; intro v;
    change (if k v ≠ 0 then 1 else 0) = k v ↔ k v ≤ 1; split_ifs <;> omega

omit [Finite F] in
private lemma zeroCut (n : ℕ) : Nat.card (smooth (F := F) n 0) = if n = 0 then 1 else 0 := by
  classical
  rw [Nat.card_congr (equivB (F := F) n 0)];
  have E (b : bags (F := F) n 0) : b.val = 0 := by
    apply Multiset.eq_zero_of_forall_notMem;
    intro x h; have A := b.prop.2 x h; have H := A.2.1.natDegree_pos;
    exact (not_le_of_gt H) A.2.2
  split_ifs with Z
  · subst n; apply Nat.card_eq_one_iff_unique.mpr;
    exact ⟨⟨fun a b ↦ Subtype.ext ((E a).trans (E b).symm)⟩, ⟨⟨0, by simp [weight], by simp⟩⟩⟩
  · rw [Nat.card_eq_zero]; left; constructor; intro b; have H := b.prop.1; rw [E b] at H;
    exact Z (by simpa [weight] using H.symm)

end
end SmoothPolynomial
open SmoothPolynomial Polynomial UniqueFactorizationMonoid

/-- **Multiplicities of top-degree factors of smooth polynomials.**

Let $N(n,m)$ count monic degree-$n$ polynomials over a finite field whose irreducible
factors have degree at most $m$. For $m\ge1$, let $I$ count the monic irreducibles of
degree $m$. Suppose exactly $s$ distinct factors of this degree occur, with total
multiplicity $j$. For $1\le s\le\min(j,I)$ and $mj\le n$, their stratum has size
$\binom{I}{s}\binom{j-1}{s-1}N(n-mj,m-1)$. With no such factors it has size $N(n,m-1)$;
impossible strata have size zero. Only the constant one survives the degree-zero cutoff.
For $n\ge m$, choosing one distinct factor of degree $m$ counts $I N(n-m,m)$ incidences.
This equals the number of polynomials with such a factor exactly if $n < 2m$ or $I\le1$.

Source: A. Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=36),
MSRI Publications 44 (2008), §5.2, pp. 302–303, discusses the finite-field smooth count
and its product over irreducibles. The multiplicity strata and the distinction between
counting factors and counting polynomials are derived here. -/
public theorem smooth_polynomial_top_degree_multiplicities (F : Type*) [Field F]
    [DecidableEq F] [Finite F] (n m : ℕ) (M : 0 < m) :
    let S (a b : ℕ) :=
      { f : F[X] // f.Monic ∧ f.natDegree = a ∧ ∀ g ∈ normalizedFactors f, g.natDegree ≤ b }
    let N (a b : ℕ) := Nat.card (S a b)
    let D := Nat.card { g : F[X] // g.Monic ∧ Irreducible g ∧ g.natDegree = m }
    let T (f : F[X]) := (normalizedFactors f).filter (fun g ↦ g.natDegree = m)
    let inc := Nat.card ((f : S n m) × ↥(T f.val).toFinset)
    N n 0 = (if n = 0 then 1 else 0) ∧
      (∀ j s : ℕ,
          Nat.card { f : S n m // (T f.val).card = j ∧ (T f.val).toFinset.card = s } =
            (if m * j ≤ n then
              (if j = 0 then (if s = 0 then 1 else 0)
                else if 0 < s ∧ s ≤ j then D.choose s * (j - 1).choose (s - 1) else 0) *
                N (n - m * j) (m - 1)
            else 0)) ∧
        (m ≤ n → inc = D * N (n - m) m ∧ (inc = N n m - N n (m - 1) ↔ n < 2 * m ∨ D ≤ 1)) := by
  intro S N D T inc; refine ⟨zeroCut (F := F) n, ?_, ?_⟩
  · intro j s;
    have e :
      { f : S n m // (T f.val).card = j ∧ (T f.val).toFinset.card = s } ≃
        strata (F := F) n m j s :=
      (equivB n m).subtypeEquiv (fun _ ↦ Iff.rfl);
    exact (Nat.card_congr e).trans (stratumCard n m j s M)
  · intro H;
    have e : ((f : S n m) × ↥(T f.val).toFinset) ≃ SmoothPolynomial.inc (F := F) n m :=
      Equiv.sigmaCongr (equivB n m) (fun f ↦ Equiv.refl _);
    have Eq : inc = Nat.card (SmoothPolynomial.inc (F := F) n m) := Nat.card_congr e; rw [Eq];
    exact counted M H

end MetaMathlibExt
