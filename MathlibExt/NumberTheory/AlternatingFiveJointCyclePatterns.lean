/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FrobeniusDensity
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.GroupTheory.GroupAction.Period
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open IntermediateField Filter Topology NumberField Ideal Algebra MulAction
open scoped Pointwise Polynomial
private abbrev Five := alternatingGroup (Fin 5)
private def letter (s : Five) : Prop := s.1 0 = 0
private def edge (i j : Fin 5) : Bool := decide (i + 1 = j ∨ j + 1 = i)
private def pentagon (s : Five) : Prop := ∀ i j : Fin 5, edge (s.1 i) (s.1 j) = edge i j
private instance letterDec (s : Five) : Decidable (letter s) := by
  unfold letter; infer_instance
private instance pentaDec (s : Five) : Decidable (pentagon s) := by
  unfold pentagon; infer_instance
private def row (s : Five) : Fin 4 :=
  if s = 1 then 0 else if s ^ 2 = 1 then 1 else if s ^ 3 = 1 then 2 else 3
private def ord : Fin 4 → ℕ := ![1, 2, 3, 5]
private def n5 : Fin 4 → ℕ := ![5, 1, 2, 0]
private def n6 : Fin 4 → ℕ := ![6, 2, 0, 1]
private def tally (P : Five → Prop) [DecidablePred P] (s : Five) :=
  Finset.univ.filter fun g : Five => P (g * s * g⁻¹)
private lemma table : Fintype.card Five = 60 ∧ (Finset.univ.filter letter).card = 12 ∧
    (Finset.univ.filter pentagon).card = 10 ∧ ∀ s : Five,
      (tally letter s).card = 12 * n5 (row s) ∧ (tally pentagon s).card = 10 * n6 (row s) ∧
      s ^ (ord (row s)) = 1 ∧ (s ≠ 1 → (ord (row s)).Prime) := by decide +kernel
private lemma trueOrd (s : Five) : orderOf s = ord (row s) := by
  by_cases e : s = 1
  · subst s; simp [row, ord]
  · have h := (table.2.2.2 s).2.2
    exact (Nat.dvd_prime (h.2 e)).mp (orderOf_dvd_of_pow_eq_one h.1) |>.resolve_left (mt
        orderOf_eq_one_iff.mp e)
private abbrev G (L : Type*) [Field L] [NumberField L] := L ≃ₐ[ℚ] L
private lemma cyclicAt {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (l : ℕ) (hl : l.Prime) (unr : IsUnramifiedIn (𝓞 L) (FrobeniusDensity.ratPrimeIdeal l))
    (z : Ideal (𝓞 L)) [z.IsPrime] [z.LiesOver (FrobeniusDensity.ratPrimeIdeal l)] :
    IsCyclic (stabilizer (G L) z) ∧ Nat.card (stabilizer (G L) z) = z.inertiaDeg ℤ := by
  let p := FrobeniusDensity.ratPrimeIdeal l
  have gl := IsGaloisGroup.of_isFractionRing (G L) ℤ (𝓞 L) ℚ L
  have factPrime : Fact l.Prime := ⟨hl⟩
  have pm : p.IsMaximal := Int.ideal_span_isMaximal_of_prime l
  have nz : p ≠ ⊥ := by change Ideal.span {(l : ℤ)} ≠ ⊥; simpa using hl.ne_zero
  have zm : z.IsMaximal := (inferInstance : z.IsPrime).isMaximal
      (Ideal.ne_bot_of_liesOver_of_ne_bot nz z)
  let D := stabilizer (G L) z
  have eq := Ideal.card_inertia_eq_ramificationIdxIn (G := G L) p z
  rw [ramificationIdxIn_eq_ramificationIdx p z (G L), unr.ramificationIdx_eq_one
      (inferInstance : z.LiesOver p)] at eq
  have ic : z.inertia (G L) = ⊥ := Subgroup.card_eq_one.mp eq
  have ib : z.inertia D = ⊥ := by
    change (z.inertia (G L)).subgroupOf D = ⊥
    rw [ic]; ext x; simp
  let pField := Ideal.Quotient.field p
  let zField := Ideal.Quotient.field z
  let e := Ideal.Quotient.stabilizerQuotientInertiaEquiv (G L) p z
  have cy : IsCyclic (D ⧸ z.inertia D) := isCyclic_of_surjective _ e.symm.surjective
  let equiv := (QuotientGroup.quotientMulEquivOfEq ib).trans (QuotientGroup.quotientBot (G := D))
  refine ⟨isCyclic_of_surjective equiv.toMonoidHom equiv.surjective, ?_⟩
  rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank p z, eq, one_mul]

private lemma cardByFibers {X Y : Type*} [Finite X] [Finite Y] (f : X → Y) (P : Y → Prop)
    (n : ℕ) (hf : ∀ y, P y → Nat.card {x // f x = y} = n) :
    Nat.card {x // P (f x)} = Nat.card {y // P y}*n := by
  classical
  let ftY := Fintype.ofFinite Y
  let E : {x // P (f x)} ≃ Σ y : {y // P y}, {x // f x = y.val} :=
    { toFun := fun x => ⟨⟨f x.val, x.property⟩, ⟨x.val, rfl⟩⟩
      invFun := fun z => ⟨z.2.val, z.2.property.symm ▸ z.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩; change f x = y at hx; subst y; rfl }
  rw [Nat.card_congr E, Nat.card_sigma]
  simp [hf _ (Subtype.property _), Nat.card_eq_fintype_card]
private lemma fiberAt {Γ X : Type*} [Group Γ] [MulAction Γ X] (x y : X) (h : ∃ g : Γ, g • x = y) :
    Nat.card {g : Γ // g • x = y} = Nat.card (stabilizer Γ x) := by
  obtain ⟨g, rfl⟩ := h
  apply Nat.card_congr
  exact { toFun := fun t => ⟨g⁻¹ * t.val, by rw [mem_stabilizer_iff, mul_smul, t.property,
      inv_smul_smul]⟩
          invFun := fun t => ⟨g * t.val, by rw [mul_smul, mem_stabilizer_iff.mp t.property]⟩
          left_inv := fun t => Subtype.ext (mul_inv_cancel_left g _)
          right_inv := fun t => Subtype.ext (inv_mul_cancel_left g _) }
private lemma stabilizerSub {Γ X : Type*} [Group Γ] [Finite Γ] [MulAction Γ X] (H :
    Subgroup Γ) (y : X) :
    Nat.card (stabilizer H y) = Nat.card (stabilizer Γ y) ↔ stabilizer Γ y ≤ H := by
  let e := (Subgroup.subgroupOfEquivOfLe (inf_le_right : stabilizer Γ y ⊓ H ≤ H))
  have eq : Nat.card (stabilizer H y) = Nat.card ↥(stabilizer Γ y ⊓ H) := by
    rw [← stabilizer_subgroupOf]
    exact Nat.card_congr ((MulEquiv.subgroupCongr (by ext; simp)).trans e).toEquiv
  rw [eq]; constructor
  · intro h; exact (inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left h.ge))
  · intro h; rw [inf_eq_left.mpr h]
private abbrev Over (l : ℕ) (E : Type*) [Field E] [NumberField E] :=
    (FrobeniusDensity.ratPrimeIdeal l).primesOver (𝓞 E)
private noncomputable def countD (E : Type*) [Field E] [NumberField E] (l d : ℕ) :=
  Nat.card {q : Over l E // q.val.inertiaDeg ℤ = d}
private lemma fibreLaw {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] (E :
    IntermediateField ℚ L)
    {l : ℕ} (hl : l.Prime) (unr : IsUnramifiedIn (𝓞 L) (FrobeniusDensity.ratPrimeIdeal l))
    (z : Over l L) (σ : G L) (gen : Subgroup.zpowers σ = stabilizer (G L) z.val) :
    Nat.card {g : G L // g * σ * g⁻¹ ∈ E.fixingSubgroup} = countD E l 1 * Nat.card
        E.fixingSubgroup ∧
      ∀ q : Over l E, q.val.inertiaDeg ℤ ∣ orderOf σ := by
  classical
  let p := FrobeniusDensity.ratPrimeIdeal l; let H := E.fixingSubgroup
  have factPrime : Fact l.Prime := ⟨hl⟩
  have pm : p.IsMaximal := Int.ideal_span_isMaximal_of_prime l
  have gl := IsGaloisGroup.of_isFractionRing (G L) ℤ (𝓞 L) ℚ L
  have he : IsGaloisGroup H E L := IsGaloisGroup.intermediateField (G L) ℚ L E
  have geh := IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L
  let D := stabilizer (G L) z.val
  have ordD : Nat.card D = orderOf σ := by dsimp [D]; rw [←gen, Nat.card_zpowers]
  have dz : z.val.inertiaDeg ℤ = orderOf σ := (cyclicAt l hl unr z.val).2.symm.trans ordD
  have topdeg (y : Over l L) : y.val.inertiaDeg ℤ = orderOf σ :=
      (Ideal.inertiaDeg_eq_of_isGaloisGroup p y.val z.val (G L)).trans dz
  let under (y : Over l L) : Over l E := ⟨y.val.under (𝓞 E), Ideal.isPrime_of_liesOver
      y.val _, Ideal.LiesOver.tower_bot y.val _ p⟩
  have tor (y : Over l L) : (under y).val.inertiaDeg ℤ * y.val.inertiaDeg (𝓞 E) = orderOf σ := by
    rw [←Ideal.inertiaDeg_tower (R := ℤ) (q := (under y).val) (r := y.val)]; exact topdeg y
  have unrel (y : Over l L) : ((under y).val).ramificationIdxIn (𝓞 L) = 1 := by
    rw [ramificationIdxIn_eq_ramificationIdx _ y.val H]
    have mul := Ideal.ramificationIdx_tower (R := ℤ) (q := (under y).val) (r := y.val)
    have one := unr.ramificationIdx_eq_one (inferInstance : y.val.LiesOver p)
    exact Nat.eq_one_of_dvd_one ⟨_, by rw [←one, mul, mul_comm]⟩
  have below (q : Over l E) : ∃ y : Over l L, under y = q := by
    obtain ⟨t⟩ := (inferInstance : Nonempty (q.val.primesOver (𝓞 L)))
    exact ⟨⟨t.val, t.property.1, Ideal.LiesOver.trans t.val q.val p⟩, Subtype.ext
        (Ideal.over_def ..).symm⟩
  have trans (y : Over l L) := Ideal.exists_smul_eq_of_isGaloisGroup p z.val y.val (G L)
  let move (g : G L) : Over l L := Ideal.primesOver.mk p (g • z.val)
  have div (q : Over l E) : q.val.inertiaDeg ℤ ∣ orderOf σ := by
    obtain ⟨y, rfl⟩ := below q; exact ⟨_, (tor y).symm⟩
  have fiber (q : Over l E) (q1 : q.val.inertiaDeg ℤ = 1) : Nat.card {g : G L // under
      (move g) = q} = Nat.card H := by
    have eq := cardByFibers move (fun y => under y = q) (Nat.card D) (fun y _ => by
      have E : {g : G L // move g = y} ≃ {g : G L // g • z.val = y.val} :=
          Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
      rw [Nat.card_congr E]; exact fiberAt z.val y.val (trans y))
    rw [eq]; have E : {y : Over l L // under y = q} ≃ q.val.primesOver (𝓞 L) :=
      { toFun := fun y => ⟨y.val.val, y.val.property.1, ⟨(congrArg Subtype.val y.property).symm⟩⟩
        invFun := fun y => ⟨⟨y.val, y.property.1, Ideal.LiesOver.trans y.val q.val p⟩,
            Subtype.ext (Ideal.over_def ..).symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr E, ordD]
    change (q.val.primesOver (𝓞 L)).ncard * orderOf σ = Nat.card H
    obtain ⟨y, rfl⟩ := below q
    have fin := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (under y).val (𝓞 L) H
    rw [unrel, inertiaDegIn_eq_inertiaDeg _ y.val H, one_mul] at fin
    simpa only [←tor y, q1, one_mul] using fin
  refine ⟨?_, div⟩
  have equiv (g : G L) : g * σ * g⁻¹ ∈ H ↔ (under (move g)).val.inertiaDeg ℤ = 1 := by
    let y := move g
    have char : stabilizer (G L) y.val = Subgroup.zpowers (g * σ * g⁻¹) := by
      change stabilizer (G L) (g • z.val) = _
      rw [stabilizer_smul_eq_stabilizer_map_conj, ←gen, MonoidHom.map_zpowers]
      rfl
    have out := Ideal.card_stabilizer_eq (G := H) (under y).val y.val
    rw [unrel, inertiaDegIn_eq_inertiaDeg _ y.val H, one_mul] at out
    have full := (cyclicAt l hl unr y.val).2.trans (topdeg y)
    rw [← Subgroup.zpowers_le, ←char, ← stabilizerSub H y.val]
    change Nat.card (stabilizer H y.val) = Nat.card (stabilizer (G L) y.val) ↔ _
    convert (show y.val.inertiaDeg (𝓞 E) = orderOf σ ↔ (under y).val.inertiaDeg ℤ = 1 from
        ?_) using 2
    · exact out
    · have pos := y.val.inertiaDeg_pos (R := 𝓞 E)
      have t := tor y
      change _ ↔ (under y).val.inertiaDeg ℤ = 1
      constructor <;> intro h
      · nlinarith
      · simpa [h] using t
  exact (Nat.card_congr (Equiv.subtypeEquivRight equiv)).trans (cardByFibers (under ∘ move)
      (fun q => q.val.inertiaDeg ℤ = 1) _ fiber)

private def cycles5 : Fin 4 → List ℕ := ![[1, 1, 1, 1, 1], [1, 2, 2], [1, 1, 3], [5]]
private def cycles6 : Fin 4 → List ℕ := ![[1, 1, 1, 1, 1, 1], [1, 1, 2, 2], [3, 3], [1, 5]]
private def freq : Fin 4 → ℕ := ![1, 15, 20, 24]
private lemma countsOfTwo {X : Type*} [Fintype X] (f : X → ℕ) {n D u v : ℕ}
    (sum : ∑ x, f x = D) (one : Nat.card {x // f x = 1} = u)
    (alt : ∀ x, f x = 1 ∨ f x = n) (pos : 0 < n)
    (hd : D = u + n * v) :
    ∀ d, Nat.card {x // f x = d} = (if d = 1 then u else if d = n then v else 0) := by
  classical
  intro d; by_cases d1 : d = 1; · simpa [d1] using one
  rw [ite_eq_right d1]; by_cases dn : d = n
  · subst d; rw [ite_eq_left rfl]
    have t (x) : f x = (if f x = 1 then 1 else 0) + (if f x = n then n else 0) := by
      rcases alt x with h|h <;> simp [h, d1, Ne.symm d1]
    have sm := (Finset.sum_congr (rfl : (Finset.univ : Finset X) = Finset.univ) (fun x _ =>
        t x)).symm.trans sum
    rw [Finset.sum_add_distrib] at sm
    have s₁ : (∑ x, if f x = 1 then 1 else 0) = Nat.card {x // f x = 1} := by
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have s₂ : (∑ x, if f x = n then n else 0) = n * Nat.card {x // f x = n} := by
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype, ←Finset.sum_filter, mul_comm]
    rw [s₁, s₂, one] at sm
    exact Nat.eq_of_mul_eq_mul_left pos (by omega : n * Nat.card {x // f x = n} = n * v)
  · rw [ite_eq_right dn]; exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, h⟩ => (alt x).elim
      (fun h' => d1 (h.symm.trans h')) (fun h' => dn (h.symm.trans h'))⟩)
private lemma markCount {Γ : Type*} [Group Γ] [Finite Γ] (e : Γ ≃* Five) (H : Subgroup Γ)
    (P : Five → Prop) [DecidablePred P] (mark : ∀ g : Γ, g ∈ H ↔ P (e g)) (σ : Γ) :
    Nat.card {g : Γ // g * σ * g⁻¹ ∈ H} = (tally P (e σ)).card ∧ Nat.card H =
        (Finset.univ.filter P).card := by
  classical
  have equiv (A : Γ → Prop) (B : Five → Prop) [DecidablePred B] (h : ∀ g, A g ↔ B (e g)) :
      Nat.card {g // A g} = (Finset.univ.filter B).card := by
    rw [Nat.card_congr (e.toEquiv.subtypeEquiv h), Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact ⟨equiv _ _ (by intro g; simpa using mark (g * σ * g⁻¹)), equiv _ _ mark⟩
private lemma goodLocal {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] (E F :
    IntermediateField ℚ L)
    (e : G L ≃* Five) (me : ∀ g, g ∈ E.fixingSubgroup ↔ letter (e g))
    (mf : ∀ g, g ∈ F.fixingSubgroup ↔ pentagon (e g)) {l : ℕ} (hl : l.Prime)
    (unr : IsUnramifiedIn (𝓞 L) (FrobeniusDensity.ratPrimeIdeal l)) (z : Over l L) (σ : G L)
    (st : Subgroup.zpowers σ = stabilizer (G L) z.val) :
    let i := row (e σ)
    ∀ d, countD E l d = (cycles5 i).count d ∧ countD F l d = (cycles6 i).count d := by
  classical
  let p := FrobeniusDensity.ratPrimeIdeal l
  have hp : Fact l.Prime := ⟨hl⟩
  have pm : p.IsMaximal := Int.ideal_span_isMaximal_of_prime l
  have gl := IsGaloisGroup.of_isFractionRing (G L) ℤ (𝓞 L) ℚ L
  let i := row (e σ)
  have so : orderOf σ = ord i := (e.orderOf_eq σ).symm.trans (trueOrd _)
  have cardG : Nat.card (G L) = 60 := (Nat.card_congr e.toEquiv).trans (by
    rw [Nat.card_eq_fintype_card]; exact table.1)
  have dims (M : IntermediateField ℚ L) : Module.finrank ℤ (𝓞 M) * Nat.card
      M.fixingSubgroup = 60 := by
    have ge : IsGaloisGroup M.fixingSubgroup M L := IsGaloisGroup.intermediateField (G L) ℚ L M
    rw [NumberField.RingOfIntegers.rank, IsGaloisGroup.card_eq_finrank M.fixingSubgroup M L,
      Module.finrank_mul_finrank, ← IsGalois.card_aut_eq_finrank]; exact cardG
  have recover (M : IntermediateField ℚ L) (P : Five → Prop) [DecidablePred P] (hM : ∀ g, g
      ∈ M.fixingSubgroup ↔ P (e g))
      (m : ℕ) (mc : (tally P (e σ)).card = (Finset.univ.filter P).card * m) :
      countD M l 1 = m ∧ ∀ (q : Over l M), q.val.inertiaDeg ℤ ∣ ord i := by
    obtain ⟨a, c⟩ := markCount e _ _ hM σ; obtain ⟨f, d⟩ := fibreLaw M hl unr z σ st
    rw [a, mc, ←c, mul_comm] at f
    exact ⟨(Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := M.fixingSubgroup)) f).symm, fun
        q => so ▸ d q⟩
  obtain ⟨nE, dE⟩ := recover E letter me (n5 i) (by rw [table.2.1]; exact (table.2.2.2 _).1)
  obtain ⟨nF, dF⟩ := recover F pentagon mf (n6 i) (by rw [table.2.2.1]; exact (table.2.2.2 _).2.1)
  dsimp only
  have calcD (M : IntermediateField ℚ L) (c : List ℕ) (d : ℕ) (dm : Module.finrank ℤ (𝓞 M) = c.sum)
      (hcount : countD M l 1 = c.count 1) (dv : ∀ q : Over l M, q.val.inertiaDeg ℤ ∣ ord i)
      (types : ∀ a ∈ c, a = 1 ∨ a = ord i)
      (csum : c.sum = c.count 1 + ord i * (if ord i = 1 then 0 else c.count (ord i))) :
          countD M l d = c.count d := by
    let ft := Fintype.ofFinite (Over l M)
    have sum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 M)
    have eq (q : Over l M) : q.val.ramificationIdx ℤ = 1 := by
      obtain ⟨y⟩ := (inferInstance : Nonempty (q.val.primesOver (𝓞 L)))
      have ov := Ideal.LiesOver.trans y.val q.val p
      have v := unr.ramificationIdx_eq_one ov
      exact Nat.eq_one_of_dvd_one ⟨_, by rw [←v, Ideal.ramificationIdx_tower (q := q.val)]⟩
    simp_rw [eq, one_mul] at sum
    have ne (x) (h : x ∣ ord i) : x = 1 ∨ x = ord i := by
      rcases (by decide : ∀ j : Fin 4, ord j = 1 ∨ (ord j).Prime) i with hi|hi
      · left; rw [hi] at h; exact Nat.dvd_one.mp h
      · exact (Nat.dvd_prime hi).mp h
    have ans := countsOfTwo (fun q : Over l M => q.val.inertiaDeg ℤ) (sum.trans dm) hcount
        (fun q => ne _ (dv q))
      ((by decide : ∀ j : Fin 4, 0 < ord j) i) csum
    unfold countD; rw [ans]; by_cases h : d = 1
    · simp [h]
    · by_cases h' : d = ord i
      · subst d; simp [h]
      · have nn : d∉c := fun hc => (types d hc).elim h h'
        simp [h, h', List.count_eq_zero.mpr nn]
  have a5 := (markCount e _ _ me σ).2.trans table.2.1
  have a6 := (markCount e _ _ mf σ).2.trans table.2.2.1
  have rank5 := dims E; rw [a5] at rank5; have rank6 := dims F; rw [a6] at rank6
  intro d; constructor
  · have total : Module.finrank ℤ (𝓞 E) = (cycles5 i).sum := by
      have h := (by decide : ∀ j : Fin 4, (cycles5 j).sum = 5) i
      omega
    apply calcD E (cycles5 i) d total
      (nE.trans ((by decide : ∀ j : Fin 4, n5 j = (cycles5 j).count 1) i)) dE
    · exact (by decide : ∀ j : Fin 4, ∀ a ∈ cycles5 j, a = 1 ∨ a = ord j) i
    · exact (by decide : ∀ j : Fin 4, (cycles5 j).sum = (cycles5 j).count 1 +
        ord j * (if ord j = 1 then 0 else (cycles5 j).count (ord j))) i
  · have total : Module.finrank ℤ (𝓞 F) = (cycles6 i).sum := by
      have h := (by decide : ∀ j : Fin 4, (cycles6 j).sum = 6) i
      omega
    apply calcD F (cycles6 i) d total
      (nF.trans ((by decide : ∀ j : Fin 4, n6 j = (cycles6 j).count 1) i)) dF
    · exact (by decide : ∀ j : Fin 4, ∀ a ∈ cycles6 j, a = 1 ∨ a = ord j) i
    · exact (by decide : ∀ j : Fin 4, (cycles6 j).sum = (cycles6 j).count 1 +
        ord j * (if ord j = 1 then 0 else (cycles6 j).count (ord j))) i

private abbrev V := Fin 5
private def edges : Set (V × V) := {v | edge v.1 v.2}
private noncomputable abbrev Shapes := orbit Five edges
private lemma edgeStab (g : Five) : g ∈ stabilizer Five edges ↔ pentagon g := by
  change g • edges = edges ↔ ∀ i j, edge (g.val i) (g.val j) = edge i j
  have eq (v : V × V) : g • v ∈ g • edges ↔ v ∈ edges := by simp
  constructor
  · intro h i j; have v := eq (i, j); rw [h] at v
    change ((g.val i, g.val j) ∈ edges) ↔ (i, j) ∈ edges at v
    simpa [edges] using v
  · intro h; ext v; let a := g⁻¹ • v; have hv : g • a = v := smul_inv_smul g v; rw [←hv]
    rw [eq]; change a ∈ edges ↔ (g.val a.1, g.val a.2) ∈ edges; simp [edges, h]
private lemma fixedCount {X : Type*} [Finite X] [MulAction Five X] (x : X) (σ : Five) :
    Nat.card {g : Five // g * σ * g⁻¹ ∈ stabilizer Five x} =
      Nat.card {y : orbit Five x // σ • (y : X) = y}*Nat.card (stabilizer Five x) := by
  let move (g : Five) : orbit Five x := ⟨g⁻¹ • x, ⟨g⁻¹, rfl⟩⟩
  have eq (g : Five) : g * σ * g⁻¹ ∈ stabilizer Five x ↔ σ • (move g : X) = move g := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul]
    change g • (σ • (g⁻¹ • x)) = x ↔ _
    rw [eq_inv_smul_iff]
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq)]
  apply cardByFibers move (fun y => σ • (y : X) = y) _; intro y _
  obtain ⟨a, ha⟩ := y.property
  have e : {g : Five // move g = y} ≃ {g : Five // g • x = y.val} := (Equiv.inv
      Five).subtypeEquiv (by intro g; exact Subtype.ext_iff)
  rw [Nat.card_congr e]; exact fiberAt x y.val ⟨a, ha⟩
private lemma freqProof (i : Fin 4) : Nat.card {s : Five // row s = i} = freq i := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (by decide +kernel : ∀ j : Fin 4, (Finset.univ.filter (fun s : Five => row s =
      j)).card = freq j) i
private lemma vertexCount (s : Five) : Nat.card {x : V // s.val x = x} = n5 (row s) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact (by decide +kernel : ∀ σ :
      Five, (Finset.univ.filter (fun i : V => σ.val i = i)).card = n5 (row σ)) s
private lemma shapeCounts (s : Five) : Nat.card Shapes = 6 ∧ Nat.card {y : Shapes // s •
    y.val = y.val} = n6 (row s) := by
  have fix := fixedCount edges s
  have te := markCount (MulEquiv.refl Five) (stabilizer Five edges) pentagon edgeStab s
  have hd := te.2.trans table.2.2.1
  rw [hd, te.1] at fix
  change (tally pentagon s).card = _ at fix
  rw [(table.2.2.2 s).2.1, mul_comm 10] at fix
  have c := Nat.card_congr (orbitProdStabilizerEquivGroup Five edges)
  rw [Nat.card_prod, hd, Nat.card_eq_fintype_card (α := Five), table.1] at c
  change Nat.card Shapes * 10 = 60 at c
  change n6 (row s) * 10 = Nat.card {y : Shapes // s • y.val = y.val}*10 at fix
  exact ⟨by omega, by omega⟩
private lemma periodCounts {X : Type*} [Finite X] [MulAction Five X] (s : Five) (c : List ℕ)
    (hp : Nat.card {x : X // s • x = x} = c.count 1) (hc : Nat.card X = c.sum)
    (data : c.sum = c.count 1 + (if ord (row s) = 1 then 0 else ord (row s) * c.count (ord
        (row s))))
    (types : ∀ a ∈ c, a = 1 ∨ a = ord (row s)) (d : ℕ) :
    Nat.card {x : X // period s x = d} = d * c.count d := by
  classical
  let i := row s; let n := ord i
  have fp : Nat.card {x : X // period s x = 1} = c.count 1 :=
    (Nat.card_congr (Equiv.subtypeEquivRight (fun _ => period_eq_one_iff))).trans hp
  have alternatives (x : X) : period s x = 1 ∨ period s x = n := by
    have dv := period_dvd_orderOf s x; rw [trueOrd] at dv
    rcases (by decide : ∀ j : Fin 4, ord j = 1 ∨ (ord j).Prime) i with h|h
    · left; change _ ∣ ord i at dv; rw [h] at dv; exact Nat.dvd_one.mp dv
    · exact (Nat.dvd_prime h).mp dv
  by_cases d1 : d = 1; · simpa [d1] using fp
  by_cases dn : d = n
  · subst d
    let ft := Fintype.ofFinite X
    have sub : Nat.card {x : X // period s x = n} + Nat.card {x : X // period s x = 1} =
        Nat.card X := by
      have a := Nat.card_congr (Equiv.sumCompl (fun x : X => period s x = n))
      rw [Nat.card_sum] at a
      rw [←a]
      congr 1
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x; constructor
      · intro h; exact fun eq => d1 (eq.symm.trans h)
      · intro h; exact (alternatives x).resolve_right h
    rw [fp, hc] at sub; change c.sum = c.count 1 + (if n = 1 then 0 else n * c.count n) at data
    rw [ite_eq_right d1] at data; omega
  · have no : IsEmpty {x : X // period s x = d} := ⟨fun ⟨x, h⟩ => (alternatives x).elim
      (fun e => d1 (h.symm.trans e)) (fun e => dn (h.symm.trans e))⟩
    rw [Nat.card_of_isEmpty, List.count_eq_zero.mpr fun h => (types d h).elim d1 dn, mul_zero]
private lemma joint (s : Five) (d : ℕ) :
    Nat.card {x : V // period s x = d} = d * (cycles5 (row s)).count d ∧
    Nat.card {x : Shapes // period s x = d} = d * (cycles6 (row s)).count d := by
  let i := row s
  constructor
  · apply periodCounts
    · exact (vertexCount s).trans ((by decide : ∀ j : Fin 4, n5 j = (cycles5 j).count 1) i)
    · exact (Nat.card_fin 5).trans ((by decide : ∀ j : Fin 4, 5 = (cycles5 j).sum) i)
    · exact (by decide : ∀ j : Fin 4, (cycles5 j).sum = (cycles5 j).count 1 + (if ord j = 1
        then 0 else ord j * (cycles5 j).count (ord j))) i
    · exact (by decide : ∀ j : Fin 4, ∀ a ∈ cycles5 j, a = 1 ∨ a = ord j) i
  · apply periodCounts
    · have e : Nat.card {x : Shapes // s • x = x} = Nat.card {x : Shapes // s • x.val = x.val} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)
      rw [e, (shapeCounts s).2]; exact (by decide : ∀ j : Fin 4, n6 j = (cycles6 j).count 1) i
    · exact (shapeCounts s).1.trans ((by decide : ∀ j : Fin 4, 6 = (cycles6 j).sum) i)
    · exact (by decide : ∀ j : Fin 4, (cycles6 j).sum = (cycles6 j).count 1 + (if ord j = 1
        then 0 else ord j * (cycles6 j).count (ord j))) i
    · exact (by decide : ∀ j : Fin 4, ∀ a ∈ cycles6 j, a = 1 ∨ a = ord j) i

/-- **Joint cycle patterns on five letters and six pentagons.**
The alternating group acts on five vertices and on the six even relabelings of an unoriented
pentagon. In the same order, the pairs of cycle lengths are
$(1^5;1^6)$, $(1,2,2;1,1,2,2)$, $(1,1,3;3,3)$ and $(5;1,5)$.
Exactly 1, 15, 20 and 24 of the 60 elements have those respective patterns. Their proportions
in the group are $1/60,1/4,1/3,2/5$. The last count includes both classes of five-cycles.

For the arithmetic implication, assume a common Galois number field over the rationals,
with roots of $X^5+20X+16$ and $Y^6-100Y^4+6000Y^2+32000Y+40000$. Assume an identification
of its Galois group with the alternating group on five letters under which the subgroups
fixing the two root fields are the stabilizers of a vertex and of a fixed pentagon,
respectively. For each rational prime unramified in this field, the decomposition group at
any prime above it is cyclic. For any generator of that group, its joint cycle lengths are
the residue degrees of the prime ideals in the two root fields. The group proportions above
are not a statement about the density of primes.

Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 10, Problem 3(b), (f)–(h), pp. 4–5,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet10.pdf#page=4>. The joint action and the
explicit table are derived here. -/
public theorem alternating_five_joint_quintic_pentagon_cycle_patterns :
    let A := alternatingGroup (Fin 5)
    let pent : Set (Fin 5 × Fin 5) := {v | v.1 + 1 = v.2 ∨ v.2 + 1 = v.1}
    let Y := orbit A pent
    let C : Fin 4 → List ℕ := ![[1, 1, 1, 1, 1], [1, 2, 2], [1, 1, 3], [5]]
    let B : Fin 4 → List ℕ := ![[1, 1, 1, 1, 1, 1], [1, 1, 2, 2], [3, 3], [1, 5]]
    let index (s : A) : Fin 4 := by
      classical exact if s = 1 then 0 else if s ^ 2 = 1 then 1 else if s ^ 3 = 1 then 2 else 3
    let pattern (i : Fin 4) (s : A) := ∀ d : ℕ,
      Nat.card {x : Fin 5 // period s x = d} = d * (C i).count d ∧
      Nat.card {y : Y // period s y = d} = d * (B i).count d
    Nat.card Y = 6 ∧ Nat.card A = 60 ∧ (∀ s, pattern (index s) s) ∧
    (∀ i, Nat.card {s // pattern i s} = ![1, 15, 20, 24] i ∧
      (Nat.card {s // pattern i s} : ℚ) / Nat.card A = ![1 / 60, 1 / 4, 1 / 3, 2 / 5] i) ∧
    ∀ (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
      (a : (Polynomial.X ^ 5 + 20 * Polynomial.X + 16 : ℚ[X]).rootSet L)
      (b : (Polynomial.X ^ 6 - 100 * Polynomial.X ^ 4 + 6000 * Polynomial.X ^ 2 + 32000 *
          Polynomial.X + 40000 : ℚ[X]).rootSet L)
      (e : (L ≃ₐ[ℚ] L) ≃* A),
      (∀ g, g ∈ (ℚ⟮(a : L)⟯).fixingSubgroup ↔ (e g).val 0 = 0) →
      (∀ g, g ∈ (ℚ⟮(b : L)⟯).fixingSubgroup ↔ e g ∈ stabilizer A pent) →
      ∀ (l : ℕ), l.Prime → IsUnramifiedIn (𝓞 L) (Ideal.span {(l : ℤ)}) →
      ∀ z : (Ideal.span {(l : ℤ)}).primesOver (𝓞 L),
        IsCyclic (stabilizer (L ≃ₐ[ℚ] L) z.val) ∧
        ∀ σ : L ≃ₐ[ℚ] L, Subgroup.zpowers σ = stabilizer (L ≃ₐ[ℚ] L) z.val → ∀ d,
          Nat.card {q : (Ideal.span {(l : ℤ)}).primesOver (𝓞 ℚ⟮(a : L)⟯) //
              q.val.inertiaDeg ℤ = d} = (C (index (e σ))).count d ∧
          Nat.card {q : (Ideal.span {(l : ℤ)}).primesOver (𝓞 ℚ⟮(b : L)⟯) //
              q.val.inertiaDeg ℤ = d} = (B (index (e σ))).count d := by
  classical
  have shape : edges = ({v | v.1 + 1 = v.2 ∨ v.2 + 1 = v.1} : Set (Fin 5 × Fin 5)) := by
    ext v; simp [edges, edge]
  dsimp only; rw [←shape]
  have tot : Nat.card Five = 60 := by rw [Nat.card_eq_fintype_card]; exact table.1
  refine ⟨(shapeCounts 1).1, tot, fun s d => joint s d, fun i => ?_, ?_⟩
  · have eq : ∀ s : Five, (∀ d, Nat.card {x : V // period s x = d} = d * (cycles5 i).count d ∧
        Nat.card {y : Shapes // period s y = d} = d * (cycles6 i).count d) ↔ row s = i := by
      intro s; refine ⟨fun h => ?_, fun h => h ▸ joint s⟩
      have v := (joint s 1).1.symm.trans (h 1).1; simp only [one_mul] at v
      exact (by decide : ∀ a b : Fin 4, (cycles5 a).count 1 = (cycles5 b).count 1 → a = b) _ _ v
    have h := (Nat.card_congr (Equiv.subtypeEquivRight eq)).trans (freqProof i)
    refine ⟨h, ?_⟩
    calc _ = (freq i : ℚ) / 60 := congrArg₂ (fun x y : ℕ => (x : ℚ) / y) h tot
         _ = _ := by fin_cases i <;> norm_num [freq]
  · intro L instField instNF instGal a b e aFix bFix l hl unr z
    refine ⟨(cyclicAt l hl unr z.val).1, fun σ st d => ?_⟩
    exact goodLocal ℚ⟮(a : L)⟯ ℚ⟮(b : L)⟯ e aFix (fun g => (bFix g).trans (edgeStab (e g)))
        hl unr z σ st d
end MetaMathlibExt
