/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # One-sided and two-sided ideals in the exceptional algebra over three -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def mul (a b : (Fin 4 → ZMod 3)) : (Fin 4 → ZMod 3) :=
  ![a 0 * b 0, a 0 * b 1 + a 1 * b 3, a 0 * b 2 + a 2 * b 3, a 3 * b 3]

private def leftI (S : Submodule (ZMod 3) (Fin 4 → ZMod 3)) : Prop :=
  ∀ a x, x ∈ S → mul a x ∈ S

private def rightI (S : Submodule (ZMod 3) (Fin 4 → ZMod 3)) : Prop :=
  ∀ a x, x ∈ S → mul x a ∈ S

private def oneSide : Fin 5 → ℕ :=
  ![1, 13, 13, 2, 1]

private def twoSide : Fin 5 → ℕ :=
  ![1, 4, 1, 2, 1]

private abbrev F :=
  ZMod 3

private abbrev V :=
  Fin 3 → F

private abbrev A :=
  Fin 4 → F

private def drop3 (x : A) : V :=
  ![x 0, x 1, x 2]

private def pad (v : V) : A :=
  ![v 0, v 1, v 2, 0]

private def rev (x : A) : A :=
  ![x 3, x 1, x 2, x 0]

private theorem revRev (x : A) : rev (rev x) = x := by funext i; fin_cases i <;> rfl

private theorem revMul (a b : A) : rev (mul a b) = mul (rev b) (rev a) := by
  funext j
  fin_cases j <;> simp [mul, rev] <;> ring

private theorem shapeL (S : Submodule F A) :
    leftI S ↔ (∀ x ∈ S, x 3 = 0) ∨ (∀ x : A, x 0 = 0 → x ∈ S) := by
  classical
  constructor
  · intro L; by_cases h : ∀ x ∈ S, x 3 = 0
    · exact Or.inl h
    · push Not at h; obtain ⟨x, hx, hn⟩ := h; right; intro y hy;
      let a : A := ![0, y 1 / x 3, y 2 / x 3, y 3 / x 3];
      have eq : mul a x = y := by funext j; fin_cases j <;> simp [a, mul, hy, hn]
      exact eq ▸ L a x hx
  · rintro (h | h) a x hx
    · have e : mul a x = a 0 • x := by funext j; fin_cases j <;> simp [mul, h x hx]
      rw [e]; exact S.smul_mem _ hx
    · have q := h (mul a x - a 0 • x) (by
      simp [mul])
      exact sub_add_cancel (mul a x) (a 0 • x) ▸ S.add_mem q (S.smul_mem _ hx)

private def opp (S : Submodule F A) : Submodule F A
    where
  carrier := {x | rev x ∈ S}
  zero_mem' := by
    change rev 0 ∈ S; have e : rev 0 = 0 := by funext j; fin_cases j <;> rfl
    rw [e]; exact S.zero_mem
  add_mem' {x y} hx
    hy := by
    change rev (x + y) ∈ S;
    have e : rev (x + y) = rev x + rev y := by funext j; fin_cases j <;> rfl
    rw [e]; exact S.add_mem hx hy
  smul_mem' s x
    hx := by
    change rev (s • x) ∈ S;
    have e : rev (s • x) = s • rev x := by funext j; fin_cases j <;> rfl
    rw [e]; exact S.smul_mem s hx

private theorem oppOpp (S : Submodule F A) : opp (opp S) = S := by
  ext x
  change rev (rev x) ∈ S ↔ _; rw [revRev]

private theorem reflLR (S : Submodule F A) : leftI (opp S) ↔ rightI S := by
  constructor
  · intro h a x hx;
    have hx' : rev x ∈ opp S := by change rev (rev x) ∈ S; simpa only [revRev] using hx
    have q := h (rev a) (rev x) hx'; change rev (mul (rev a) (rev x)) ∈ S at q;
    simpa [revMul, revRev] using q
  · intro h a x hx; change rev (mul a x) ∈ S; rw [revMul]; exact h _ _ hx

private theorem shapeR (S : Submodule F A) :
    rightI S ↔ (∀ x ∈ S, x 0 = 0) ∨ (∀ x : A, x 3 = 0 → x ∈ S) := by
  rw [← reflLR, shapeL]; constructor
  · rintro (h | h)
    · left; intro x hx; apply h (rev x); change rev (rev x) ∈ S; simpa only [revRev] using hx
    · right; intro x hx; have r := h (rev x) hx; change rev (rev x) ∈ S at r;
      simpa only [revRev] using r
  · rintro (h | h)
    · exact Or.inl (fun x hx ↦ h (rev x) hx)
    · exact Or.inr (fun x hx ↦ h (rev x) hx)

private def idx (x : V) : ℕ :=
  (x 0).val + 3 * (x 1).val + 9 * (x 2).val

private def masks : Fin 28 → ℕ :=
  ![1, 7, 73, 273, 161, 262657, 1049601, 526337, 16781313, 67117057, 33570817, 2129921,
    8454145, 4325377, 511, 1838599, 117469191, 14909447, 19173961, 76620873, 38422601,
    71705361, 36750609, 25762065, 42287777, 22156449, 69773473, 134217727]

private def mark (i : Fin 28) (x : V) : Bool :=
  (masks i).testBit (idx x)

private def jump (i : Fin 28) (z : V) : Fin 28 :=
  let bits : Fin 28 → ℕ :=
    ![12686667781337367671305029716539916485664, 22480632793579051468275996905562459014177,
      26736907852892056903641332077145861732802, 29551051137727239923443095936842872601027,
      36444474420724481252652726214774751705540, 29629516956383868577234070302768871587301,
      26831289676542087480610826836277841214950, 36271626739085991093715967351948414959079,
      22470258638017967338769488456927736840712, 12952815159436684884187427582324747387401,
      22225715893142056278070642620439307371018, 36349797467522971138659794077104361522731,
      26913400473046054987563274479027286033964, 29468379188005344988519840398345781265965,
      37935995486411720313852343316993358117326, 37935995470709688855556133646352028384751,
      22481061579420503446194760307804718613008, 37935566716272299794229789629656638277169,
      37924032069355141404891809637856026652530, 27046627427801528780528580900772220890995,
      37638239328558827345925628216755655176052, 29769210891856249634275470520602402353013,
      37723318797923784541732259901777248120694, 37930512420770646375140052188316097703799,
      37808264983688046103753403169528528891768, 37933334431736342642981499218240967929721,
      36574865978123533133622510505393754337146, 37935995486411720313852343331748094799739];
  Fin.ofNat 28 (((bits i) >>> (5 * idx z)) % 32)

private def vOf (j : Fin 27) : V :=
  ![(j.val : ℕ), ((j.val / 3 : ℕ) : F), ((j.val / 9 : ℕ) : F)]

private theorem reprV (x : V) : ∃ j : Fin 27, vOf j = x := by revert x; decide +kernel

private theorem subVLaw (i : Fin 28) :
    mark i 0 = true ∧
      (∀ x y : V, mark i x = true → mark i y = true → mark i (x + y) = true) ∧
        ∀ c : F, ∀ x : V, mark i x = true → mark i (c • x) = true := by
  have cert :
    ∀ i : Fin 28,
      mark i 0 = true ∧
        (∀ a b : Fin 27,
            mark i (vOf a) = true → mark i (vOf b) = true → mark i (vOf a + vOf b) = true) ∧
          ∀ c : F, ∀ a : Fin 27, mark i (vOf a) = true → mark i (c • vOf a) = true :=
    by decide +kernel
  refine ⟨(cert i).1, ?_, ?_⟩
  · intro x y; obtain ⟨a, rfl⟩ := reprV x; obtain ⟨b, rfl⟩ := reprV y; exact (cert i).2.1 a b
  · intro c x; obtain ⟨a, rfl⟩ := reprV x; exact (cert i).2.2 c a

private def subV (c : Fin 28) : Submodule F V
    where
  carrier := {x | mark c x = true}
  zero_mem' := (subVLaw c).1
  add_mem' {x y} := (subVLaw c).2.1 x y
  smul_mem' := (subVLaw c).2.2

private theorem extStep (c : Fin 28) (z x : V) :
    mark (jump c z) x = true ↔
      mark c x = true ∨ mark c (x - z) = true ∨ mark c (x + z) = true := by
  obtain ⟨a, rfl⟩ := reprV z; obtain ⟨b, rfl⟩ := reprV x
  exact
    (by decide +kernel :
        ∀ c : Fin 28,
          ∀ a b : Fin 27,
            mark (jump c (vOf a)) (vOf b) = true ↔
              mark c (vOf b) = true ∨
                mark c (vOf b - vOf a) = true ∨ mark c (vOf b + vOf a) = true)
      c a b

private theorem exhaustV (S : Submodule F V) : ∃ c : Fin 28, subV c = S := by
  classical
  have extend (l : List V) (hl : ∀ u ∈ l, u ∈ S) :
    ∃ c : Fin 28, (∀ u ∈ l, u ∈ subV c) ∧ subV c ≤ S := by
    induction l with
    | nil =>
      refine ⟨0, by simp, ?_⟩; intro x hx; change mark 0 x = true at hx
      rw [(by decide +kernel : ∀ v : V, mark 0 v = true ↔ v = 0) x] at hx; simp [hx]
    | cons z l ih =>
      have hz : z ∈ S := hl z (by
      simp)
      obtain ⟨c, mem, sub⟩ := ih (fun u hu ↦ hl u (by simp [hu])); refine ⟨jump c z, ?_, ?_⟩
      · intro u hu; apply (extStep _ _ _).mpr; rcases List.mem_cons.mp hu with rfl | old
        · right; left; rw [sub_self]; exact (subVLaw c).1
        · exact Or.inl (mem u old)
      · intro u hu; rcases (extStep c z u).mp hu with hold | minus | plus
        · exact sub hold
        · simpa using S.add_mem (sub (show u - z ∈ subV c from minus)) hz
        · simpa using S.sub_mem (sub (show u + z ∈ subV c from plus)) hz
  let s := univ.filter (fun x : V ↦ x ∈ S);
  obtain ⟨c, mem, sub⟩ :=
    extend s.toList (by
  intro u hu; exact (mem_filter.mp (Finset.mem_toList.mp hu)).2)
  exact
    ⟨c,
      le_antisymm sub
        (fun x hx ↦ mem x (Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ x, hx⟩)))⟩

private def lowSpace (S : Submodule F V) : Submodule F A
    where
  carrier := {x | x 3 = 0 ∧ drop3 x ∈ S}
  zero_mem' :=
    ⟨rfl, by
      have e : drop3 0 = 0 := by funext j; fin_cases j <;> rfl
      rw [e]; exact S.zero_mem⟩
  add_mem' {x y} hx
    hy :=
    ⟨by change x 3 + y 3 = 0; rw [hx.1, hy.1, add_zero],
      by
      have e : drop3 (x + y) = drop3 x + drop3 y := by funext j; fin_cases j <;> rfl
      rw [e]; exact S.add_mem hx.2 hy.2⟩
  smul_mem' c x
    hx :=
    ⟨by change c * x 3 = 0; rw [hx.1, mul_zero],
      by
      have e : drop3 (c • x) = c • drop3 x := by funext j; fin_cases j <;> rfl
      rw [e]; exact S.smul_mem _ hx.2⟩

private def projSpace (S : Submodule F A) : Submodule F V
    where
  carrier := {x | pad x ∈ S}
  zero_mem' := by
    change pad 0 ∈ S; have e : pad 0 = 0 := by funext j; fin_cases j <;> rfl
    rw [e]; exact S.zero_mem
  add_mem' {x y} hx
    hy := by
    change pad (x + y) ∈ S;
    have e : pad (x + y) = pad x + pad y := by funext j; fin_cases j <;> rfl
    rw [e]; exact S.add_mem hx hy
  smul_mem' c x
    hx := by
    change pad (c • x) ∈ S;
    have e : pad (c • x) = c • pad x := by funext j; fin_cases j <;> simp [pad]
    rw [e]; exact S.smul_mem _ hx

private def highSpace : Submodule F A
    where
  carrier := {x | x 0 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by change x 0 + y 0 = 0; rw [hx, hy, add_zero]
  smul_mem' c x hx := by change c * x 0 = 0; rw [hx, mul_zero]

private def cell (c : Fin 30) : Submodule F A :=
  if h : c.val < 28 then lowSpace (subV ⟨c.val, h⟩) else if c.val = 28 then highSpace else ⊤

private def contains (c : Fin 30) (x : A) : Bool :=
  if h : c.val < 28 then decide (x 3 = 0) && mark ⟨c.val, h⟩ (drop3 x)
  else if c.val = 28 then decide (x 0 = 0) else true

private theorem memCell (c : Fin 30) (x : A) : x ∈ cell c ↔ contains c x = true := by
  unfold cell contains; split_ifs <;> simp [lowSpace, subV, highSpace]

private theorem leftCell (c : Fin 30) : leftI (cell c) := by
  rw [shapeL]; unfold cell; split_ifs
  · exact Or.inl (fun _ h ↦ h.1)
  · exact Or.inr (fun _ h ↦ h)
  · exact Or.inr (fun _ _ ↦ Submodule.mem_top)

private theorem fullWhen (S : Submodule F A) (h : ∀ x : A, x 0 = 0 → x ∈ S) (v : A)
    (hv : v ∈ S) (hn : v 0 ≠ 0) : S = ⊤ := by
  apply top_unique; intro x _
  let c : F := x 0 / v 0;
  have q : x - c • v ∈ S := h _ (by
  change x 0 - c * v 0 = 0; simp [c, hn])
  simpa using S.add_mem q (S.smul_mem c hv)

private theorem leftEx (S : Submodule F A) (h : leftI S) : ∃ c : Fin 30, cell c = S := by
  classical
  rcases (shapeL S).mp h with h | h
  · obtain ⟨c, hc⟩ := exhaustV (projSpace S); let j : Fin 30 := ⟨c.val, by omega⟩;
    refine ⟨j, ?_⟩; have ec : cell j = lowSpace (subV c) := by simp [cell, j, c.isLt]
    rw [ec, hc]; ext x; change x 3 = 0 ∧ pad (drop3 x) ∈ S ↔ x ∈ S;
    have e (ht : x 3 = 0) : pad (drop3 x) = x := by
      funext i
      fin_cases i <;> simp [pad, drop3, ht]
    constructor
    · rintro ⟨ht, hx⟩; simpa only [e ht] using hx
    · intro hx; exact ⟨h x hx, (e (h x hx)) ▸ hx⟩
  · by_cases s : ∀ v ∈ S, v 0 = 0
    · refine ⟨28, ?_⟩; change highSpace = S; exact le_antisymm h s
    · push Not at s; obtain ⟨v, hv, hn⟩ := s; exact ⟨29, (fullWhen S h v hv hn).symm⟩

private theorem injCell : Function.Injective cell := by
  intro a b h
  apply
    (by
  decide +kernel : ∀ a b : Fin 30, (∀ x : A, contains a x = contains b x) → a = b) a b
  intro x; apply Bool.eq_iff_iff.mpr; rw [← memCell, ← memCell, h]

private def dimTab : Fin 30 → ℕ :=
  ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 4]

private def bilateral (c : Fin 30) : Bool :=
  decide ((∀ x : A, contains c x = true → x 0 = 0) ∨ (∀ x : A, x 3 = 0 → contains c x = true))

private theorem bothCell (c : Fin 30) : rightI (cell c) ↔ bilateral c = true := by
  simp only [shapeR, bilateral, decide_eq_true_eq, memCell]

private theorem cellDim (c : Fin 30) : Module.finrank F (cell c) = dimTab c := by
  apply Nat.pow_right_injective (a := 3) (by
  decide)
  have z := Module.natCard_eq_pow_finrank (K := F) (V := cell c); rw [Nat.card_zmod] at z;
  change 3 ^ Module.finrank F (cell c) = _; rw [← z];
  let e : (cell c) ≃ { x : A // contains c x = true } :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun x ↦ memCell c x);
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype];
  exact
    (by decide +kernel :
        ∀ c : Fin 30, (univ.filter (fun x : A ↦ contains c x = true)).card = 3 ^ dimTab c)
      c

private theorem dataCount (d : Fin 5) (b : Bool) :
    (univ.filter (fun c : Fin 30 ↦ (b = true → bilateral c = true) ∧ dimTab c = d.val)).card =
      (if b then twoSide d else oneSide d) :=
  by revert d b; decide +kernel

private theorem leftCount (d : Fin 5) (b : Bool) :
    Nat.card
        { S : Submodule F A //
          leftI S ∧ (b = true → rightI S) ∧ Module.finrank F S = d.val } =
      (if b then twoSide d else oneSide d) := by
  let U := { c : Fin 30 // (b = true → bilateral c = true) ∧ dimTab c = d.val };
  let W :=
    { S : Submodule F A // leftI S ∧ (b = true → rightI S) ∧ Module.finrank F S = d.val }
  let f : U → W := fun c ↦
    ⟨cell c.val, leftCell _, fun h ↦ (bothCell _).mpr (c.property.1 h),
      (cellDim _).trans c.property.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h; exact Subtype.ext (injCell (congrArg Subtype.val h))
    · rintro ⟨S, h⟩; obtain ⟨c, rfl⟩ := leftEx _ h.1;
      exact ⟨⟨c, fun hb ↦ (bothCell _).mp (h.2.1 hb), (cellDim _).symm.trans h.2.2⟩, rfl⟩
  change Nat.card W = _; rw [← Nat.card_congr (Equiv.ofBijective f bij)]; unfold U;
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact dataCount d b

private theorem dimOpp (S : Submodule F A) : Module.finrank F (opp S) = Module.finrank F S := by
  let e : (opp S) ≃ S :=
    { toFun := fun x ↦ ⟨rev x.val, x.property⟩,
      invFun := fun x ↦
        ⟨rev x.val, by change rev (rev x.val) ∈ S; simpa only [revRev] using x.property⟩,
      left_inv := fun x ↦ Subtype.ext (revRev x.val),
      right_inv := fun x ↦ Subtype.ext (revRev x.val) };
  apply Nat.pow_right_injective (a := 3) (by
  decide); have h := Nat.card_congr e
  rw [Module.natCard_eq_pow_finrank (K := F) (V := ↥(opp S)),
    Module.natCard_eq_pow_finrank (K := F) (V := ↥S), Nat.card_zmod] at h;
  exact h

private theorem census (d : Fin 5) :
    Nat.card { S : Submodule F A // leftI S ∧ Module.finrank F S = d.val } = oneSide d ∧
      Nat.card { S : Submodule F A // rightI S ∧ Module.finrank F S = d.val } = oneSide d ∧
        Nat.card { S : Submodule F A // leftI S ∧ rightI S ∧ Module.finrank F S = d.val } =
          twoSide d := by
  have l :
    Nat.card { S : Submodule F A // leftI S ∧ Module.finrank F S = d.val } = oneSide d := by
    simpa using leftCount d false
  refine ⟨l, ?_, by simpa using leftCount d true⟩
  let e :
    { S : Submodule F A // rightI S ∧ Module.finrank F S = d.val } ≃
      { S : Submodule F A // leftI S ∧ Module.finrank F S = d.val } :=
    {
      toFun := fun S ↦
        ⟨opp S.val, (reflLR _).mpr S.property.1, (dimOpp _).trans S.property.2⟩,
      invFun := fun S ↦
        ⟨opp S.val, by rw [← reflLR, oppOpp]; exact S.property.1,
          (dimOpp _).trans S.property.2⟩,
      left_inv := fun S ↦ Subtype.ext (oppOpp S.val),
      right_inv := fun S ↦ Subtype.ext (oppOpp S.val) };
  rw [Nat.card_congr e, l]

/-- **One-sided and two-sided ideals in the exceptional algebra over three**

Over $\mathbb F_3$ take the exceptional algebra $\mathbb F_3\oplus M$, with
$M=\mathbb F_3^3$ and $mn=m_1n$ for $m,n\in M$. In coordinates $(s,v,t)$ with
$v\in\mathbb F_3^2$ the product is $(s,v,t)(s',v',t')=(ss',sv'+t'v,tt')$.
A subspace is a left ideal exactly when it lies in $t=0$ or contains $s=0$.
For right ideals the roles of $s$ and $t$ are reversed. Thus a two-sided ideal is a
subspace of $s=t=0$, one of the two coordinate hyperplanes, or the entire algebra.
By dimension $0,1,2,3,4$ the counts are $1,13,13,2,1$ for left ideals and for right
ideals, and $1,4,1,2,1$ for two-sided ideals.

Source: John Voight, [Characterizing quaternion rings over an arbitrary base](https://jvoight.github.io/articles/quatchar-052618.pdf#page=9),
Definition 1.4, p. 4, and Example 2.8, p. 9, multiplication laws (E). The ideal
classification and counts over the field of three elements are derived here. -/
public theorem one_sided_and_two_sided_ideals_in_the_exceptional_algebra_over_three :
    let mul (a b : (Fin 4 → ZMod 3)) : (Fin 4 → ZMod 3) :=
      ![a 0 * b 0, a 0 * b 1 + a 1 * b 3, a 0 * b 2 + a 2 * b 3, a 3 * b 3]
    let leftI (S : Submodule (ZMod 3) (Fin 4 → ZMod 3)) : Prop := ∀ a x, x ∈ S → mul a x ∈ S
    let rightI (S : Submodule (ZMod 3) (Fin 4 → ZMod 3)) : Prop := ∀ a x, x ∈ S → mul x a ∈ S
    let oneSide : Fin 5 → ℕ := ![1, 13, 13, 2, 1]
    let twoSide : Fin 5 → ℕ := ![1, 4, 1, 2, 1]
    (∀ S : Submodule (ZMod 3) (Fin 4 → ZMod 3),
        leftI S ↔ (∀ x ∈ S, x 3 = 0) ∨ (∀ x : (Fin 4 → ZMod 3), x 0 = 0 → x ∈ S)) ∧
      (∀ S : Submodule (ZMod 3) (Fin 4 → ZMod 3),
          rightI S ↔ (∀ x ∈ S, x 0 = 0) ∨ (∀ x : (Fin 4 → ZMod 3), x 3 = 0 → x ∈ S)) ∧
        ∀ d : Fin 5,
          Nat.card
                { S : Submodule (ZMod 3) (Fin 4 → ZMod 3) //
                  leftI S ∧ Module.finrank (ZMod 3) S = d.val } =
              oneSide d ∧
            Nat.card
                  { S : Submodule (ZMod 3) (Fin 4 → ZMod 3) //
                    rightI S ∧ Module.finrank (ZMod 3) S = d.val } =
                oneSide d ∧
              Nat.card
                  { S : Submodule (ZMod 3) (Fin 4 → ZMod 3) //
                    leftI S ∧ rightI S ∧ Module.finrank (ZMod 3) S = d.val } =
                twoSide d := by
  intro mul leftI rightI oneSide twoSide
  exact ⟨shapeL, shapeR, census⟩

end MetaMathlibExt
