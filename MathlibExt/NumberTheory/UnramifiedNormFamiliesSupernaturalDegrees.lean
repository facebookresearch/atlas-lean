/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.ZMod
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic

/-!
# Unramified norm families and their inverse limits
-/

namespace ZMod
open Finset
private abbrev Pr :=
  Nat.Primes

private abbrev closedD (D : Set ℕ) :=
  0 ∉ D ∧ 1 ∈ D ∧ (∀ a b : ℕ, a ∣ b → b ∈ D → a ∈ D) ∧ ∀ a ∈ D, ∀ b ∈ D, Nat.lcm a b ∈ D

private lemma initial {T : ℕ → Prop} (zero : T 0) (down : ∀ a b, a ≤ b → T b → T a) :
    ∃! e : WithTop ℕ, ∀ k : ℕ, T k ↔ (k : WithTop ℕ) ≤ e := by
  classical
  have uniq {e f : WithTop ℕ} (h : ∀ n : ℕ, ((n : WithTop ℕ) ≤ e) ↔ (n : WithTop ℕ) ≤ f) :
    e = f := by
    induction e using WithTop.recTopCoe <;> induction f using WithTop.recTopCoe
    · rfl
    · rename_i b; have u := (h (b + 1)).mp le_top
      exact False.elim (Nat.not_succ_le_self _ (WithTop.coe_le_coe.mp u))
    · rename_i a; have u := (h (a + 1)).mpr le_top
      exact False.elim (Nat.not_succ_le_self _ (WithTop.coe_le_coe.mp u))
    · rename_i a b; exact le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl)
  suffices ex : ∃ e : WithTop ℕ, ∀ k : ℕ, T k ↔ (k : WithTop ℕ) ≤ e by
    obtain ⟨e, h⟩ := ex; exact ⟨e, h, fun y hy => uniq (fun n => (hy n).symm.trans (h n))⟩
  by_cases full : ∀ k, T k
  · exact ⟨⊤, fun k => iff_of_true (full k) le_top⟩
  · have ex : ∃ k, ¬T k := not_forall.mp full; let b := Nat.find ex
    have hb : ¬T b := Nat.find_spec ex; have hp : b ≠ 0 := fun h => hb (h ▸ zero)
    refine ⟨(↑(b - 1 : ℕ) : WithTop ℕ), fun k => ?_⟩; norm_cast; constructor
    · intro h; by_contra! no; exact hb (down _ _ (by omega) h)
    · intro le; exact not_not.mp (Nat.find_min ex (show k < b by omega))

private lemma powerTest {D : Set ℕ} (h : closedD D) {d : ℕ} (hd : d ≠ 0) :
    d ∈ D ↔ ∀ p : Pr, p.val ^ (d.factorization p.val) ∈ D := by
  refine ⟨fun mem p => h.2.2.1 _ _ (Nat.ordProj_dvd ..) mem, ?_⟩; intro all
  have prod (s : Finset ℕ) (sub : s ⊆ d.primeFactors) :
    (∏ p ∈ s, p ^ d.factorization p) ∈ D := by
    induction s using Finset.induction_on with
    | empty => simpa using h.2.1
    | @insert a s na ih =>
      have ha := sub (Finset.mem_insert_self a s)
      have hs : s ⊆ d.primeFactors := fun x hx => sub (Finset.mem_insert_of_mem hx)
      rw [Finset.prod_insert na]
      have cop : (a ^ d.factorization a).Coprime (∏ p ∈ s, p ^ d.factorization p) :=
        Nat.coprime_prod_right_iff.mpr
          (fun p hp =>
            ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
                      (Nat.prime_of_mem_primeFactors (hs hp))).mpr
                  (fun e => na (e ▸ hp))).pow
              _ _)
      rw [← cop.lcm_eq_mul]
      exact h.2.2.2 _ (all ⟨_, Nat.prime_of_mem_primeFactors ha⟩) _ (ih hs)
  have mem := prod d.primeFactors (fun _ h => h)
  rwa [← Nat.prod_primeFactors_pow_factorization hd] at mem

private lemma bounds {D : Set ℕ} (h : closedD D) :
    ∃! e : Pr → WithTop ℕ,
      ∀ d : ℕ, d ≠ 0 → (d ∈ D ↔ ∀ p : Pr, (d.factorization p.val : WithTop ℕ) ≤ e p) := by
  classical
  have power (p : Pr) :=
    initial (T := fun k => p.val ^ k ∈ D) (by simpa using h.2.1)
      (fun a b le => h.2.2.1 _ _ (pow_dvd_pow _ le))
  choose e prop un using power
  have eq (d : ℕ) (hd : d ≠ 0) :=
    (powerTest h hd).trans (forall_congr' (fun p => prop p _))
  refine ⟨e, eq, ?_⟩; intro f hf; funext p; apply un; intro k
  rw [hf _ (pow_ne_zero _ p.property.ne_zero)]; constructor
  · intro all
    simpa only [p.property.factorization_pow, p.property.factorization_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same] using all p
  · intro le q; by_cases same : p = q
    · subst q; simpa [p.property.factorization_pow] using le
    · have ne : p.val ≠ q.val := fun e => same (Subtype.ext e)
      simp [p.property.factorization_pow, ne]

private noncomputable def drop {a b : ℕ} (h : a ∣ b) : ZMod b →+* ZMod a :=
  ZMod.castHom h _

private lemma dropDrop {a b c : ℕ} (i : a ∣ b) (j : b ∣ c) (x : ZMod c) :
    drop i (drop j x) = drop (i.trans j) x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x; simp [drop]

private abbrev deg (D : Set ℕ) :=
  ↥D

private noncomputable def lim (D : Set ℕ) : Subring ((d : deg D) → ZMod d.val)
    where
  carrier := {f | ∀ (a b : deg D) (h : a.val ∣ b.val), drop h (f b) = f a}
  one_mem' := fun _ _ _ => map_one _
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun {_ _} hf hg a b h =>
    (map_add _ _ _).trans (congrArg₂ (· + ·) (hf a b h) (hg a b h))
  neg_mem' := fun {_} hf a b h => (map_neg _ _).trans (congrArg Neg.neg (hf a b h))
  mul_mem' := fun {_ _} hf hg a b h =>
    (map_mul _ _ _).trans (congrArg₂ (· * ·) (hf a b h) (hg a b h))

private noncomputable def ev {D : Set ℕ} (d : deg D) : lim D →+* ZMod d.val :=
  (Pi.evalRingHom _ d).comp (lim D).subtype

private local instance supernaturalPrime (p : Pr) : Fact p.val.Prime :=
  ⟨p.property⟩

private abbrev finB (e : Pr → WithTop ℕ) :=
  { a : Pr × ℕ // e a.1 = (a.2 : WithTop ℕ) }

private abbrev infB (e : Pr → WithTop ℕ) :=
  { p : Pr // e p = ⊤ }

private abbrev box (e : Pr → WithTop ℕ) :=
  ((a : finB e) → ZMod (a.val.1.val ^ a.val.2)) × ((p : infB e) → ℤ_[p.val.val])

private noncomputable def readPow {e : Pr → WithTop ℕ} (p : Pr) (k : ℕ)
    (ok : (k : WithTop ℕ) ≤ e p) : box e →+* ZMod (p.val ^ k) := by
  classical
  by_cases t : e p = ⊤
  · exact
      (PadicInt.toZModPow k).comp
        ((Pi.evalRingHom (fun q : infB e => ℤ_[q.val.val]) ⟨p, t⟩).comp
          (RingHom.snd ((a : finB e) → ZMod (a.val.1.val ^ a.val.2)) _))
  · let b := (e p).untop t; have hb : (↑b : WithTop ℕ) = e p := WithTop.coe_untop ..
    have le : k ≤ b := by rw [← hb] at ok; exact_mod_cast ok
    exact
      (drop (pow_dvd_pow p.val le)).comp
        ((Pi.evalRingHom (fun a : finB e => ZMod (a.val.1.val ^ a.val.2))
              ⟨(p, b), hb.symm⟩).comp
          (RingHom.fst _ ((q : infB e) → ℤ_[q.val.val])))

private lemma rinf {e : Pr → WithTop ℕ} (p : Pr) (t : e p = ⊤) (k : ℕ)
    (h : (k : WithTop ℕ) ≤ e p) (x : box e) :
    readPow p k h x = PadicInt.toZModPow k (x.2 ⟨p, t⟩) := by classical simp [readPow, t]

private lemma rfin {e : Pr → WithTop ℕ} (p : Pr) (b : ℕ) (t : e p = (b : WithTop ℕ))
    (k : ℕ) (h : (k : WithTop ℕ) ≤ e p) (hb : k ≤ b) (x : box e) :
    readPow p k h x = drop (pow_dvd_pow p.val hb) (x.1 ⟨(p, b), t⟩) := by
  classical
  have nt : e p ≠ ⊤ := by rw [t]; exact WithTop.coe_ne_top
  have eq : (e p).untop nt = b := by
    apply WithTop.coe_injective
    rw [WithTop.coe_untop, t]; rfl
  subst b; simp only [readPow, dite_eq_right nt]; rfl

private lemma rcompat {e : Pr → WithTop ℕ} (p : Pr) {a b : ℕ} (h : a ≤ b)
    (hb : (b : WithTop ℕ) ≤ e p) (ha : (a : WithTop ℕ) ≤ e p) (x : box e) :
    drop (pow_dvd_pow p.val h) (readPow p b hb x) = readPow p a ha x := by
  rcases eq_or_ne (e p) ⊤ with ht | hn
  · rw [rinf _ ht, rinf _ ht]; exact PadicInt.cast_toZModPow _ _ h _
  · let k := (e p).untop hn
    have hk : e p = (↑k : WithTop ℕ) := (WithTop.coe_untop ..).symm
    have bk : b ≤ k := by rw [hk] at hb; exact_mod_cast hb
    rw [rfin _ _ hk _ _ bk, rfin _ _ hk _ _ (h.trans bk), dropDrop]

private lemma contP (p : Pr) (k : ℕ) :
    Continuous (PadicInt.toZModPow k : ℤ_[p.val] → ZMod _) := by
  apply continuous_iff_continuousAt.mpr; intro x
  apply Filter.EventuallyEq.continuousAt (y := PadicInt.toZModPow k x)
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  filter_upwards [Metric.ball_mem_nhds x (zpow_pos hp (-(k : ℤ)))] with y hy
  apply sub_eq_zero.mp
  rw [← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ←
    PadicInt.norm_le_pow_iff_mem_span_pow]
  exact (show dist y x < _ from hy).le

private lemma contR {e : Pr → WithTop ℕ} (p : Pr) (k : ℕ) (h : (k : WithTop ℕ) ≤ e p) :
    Continuous (readPow p k h) := by
  rcases eq_or_ne (e p) ⊤ with ht | hn
  · exact
      (by
        simpa only [Function.comp_def, funext (rinf p ht k h)] using
          (contP p k).comp ((continuous_apply (⟨p, ht⟩ : infB e)).comp continuous_snd))
  · let b := (e p).untop hn
    have hb : e p = (↑b : WithTop ℕ) := (WithTop.coe_untop ..).symm
    have kb : k ≤ b := by rw [hb] at h; exact_mod_cast h
    rw [funext (rfin p b hb k h kb)]
    exact
      continuous_of_discreteTopology.comp
        ((continuous_apply (⟨(p, b), hb⟩ : finB e)).comp continuous_fst)

private abbrev fits (D : Set ℕ) (e : Pr → WithTop ℕ) :=
  ∀ d : ℕ, d ≠ 0 → (d ∈ D ↔ ∀ p : Pr, (d.factorization p.val : WithTop ℕ) ≤ e p)

private lemma pureMem {D : Set ℕ} {e : Pr → WithTop ℕ} (fit : fits D e) (p : Pr) (k : ℕ)
    (h : (k : WithTop ℕ) ≤ e p) : p.val ^ k ∈ D := by
  apply (fit _ (pow_ne_zero _ p.property.ne_zero)).mpr; intro q; by_cases eq : p = q
  · subst q; simpa [p.property.factorization_pow] using h
  · have ne : p.val ≠ q.val := fun f => eq (Subtype.ext f)
    simp [p.property.factorization_pow, ne]

private noncomputable def assemble {D : Set ℕ} {e : Pr → WithTop ℕ} (hd : 0 ∉ D)
    (fit : fits D e) (d : deg D) : box e →+* ZMod d.val := by
  classical have nd : d.val ≠ 0 := fun eq => hd (eq ▸ d.property)
  exact
    (ZMod.equivPi d.val nd).symm.toRingHom.comp
      (RingHom.pi
        (fun a : d.val.primeFactors =>
          let p : Pr := ⟨a.val, Nat.prime_of_mem_primeFactors a.property⟩
          readPow p _ ((fit d.val nd).mp d.property p)))

private lemma crt {d : ℕ} (nd : d ≠ 0) (a : d.primeFactors) (x : ZMod d) :
    ZMod.equivPi d nd x a = drop (Nat.ordProj_dvd d a.val) x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x; simp [drop]

private lemma component {D : Set ℕ} {e : Pr → WithTop ℕ} (hd : 0 ∉ D) (fit : fits D e)
    (d : deg D) (p : Pr) (x : box e) :
    let nd : d.val ≠ 0 := fun eq => hd (eq ▸ d.property)
    drop (Nat.ordProj_dvd d.val p.val) (assemble hd fit d x) =
      readPow p _ ((fit _ nd).mp d.property p) x := by
  intro nd; by_cases mem : p.val ∈ d.val.primeFactors
  · let a : d.val.primeFactors := ⟨p.val, mem⟩; rw [← crt nd a]
    change ZMod.equivPi d.val nd ((ZMod.equivPi d.val nd).symm _) a = _
    rw [RingEquiv.apply_symm_apply]; rfl
  · have no : ¬p.val ∣ d.val := fun dv =>
      mem (Nat.mem_primeFactors.mpr ⟨p.property, dv, nd⟩)
    have sub : Subsingleton (ZMod (p.val ^ d.val.factorization p.val)) := by
      rw [Nat.factorization_eq_zero_of_not_dvd no, pow_zero]; infer_instance
    exact Subsingleton.elim ..

private lemma assembled {D : Set ℕ} {e : Pr → WithTop ℕ} (hd : 0 ∉ D) (fit : fits D e)
    (x : box e) (a b : deg D) (h : a.val ∣ b.val) :
    drop h (assemble hd fit b x) = assemble hd fit a x := by
  have na : a.val ≠ 0 := fun eq => hd (eq ▸ a.property)
  have nb : b.val ≠ 0 := fun eq => hd (eq ▸ b.property)
  apply (ZMod.equivPi a.val na).injective; funext q
  let p : Pr := ⟨q.val, Nat.prime_of_mem_primeFactors q.property⟩
  let k := a.val.factorization p.val; let l := b.val.factorization p.val
  have le : k ≤ l := (Nat.factorization_le_iff_dvd na nb).mpr h p.val
  rw [crt, crt, dropDrop]
  change drop _ (assemble hd fit b x) = drop (Nat.ordProj_dvd a.val p.val) _
  rw [← dropDrop (pow_dvd_pow p.val le) (Nat.ordProj_dvd b.val p.val),
    component hd fit b p, component hd fit a p, rcompat p le]

private noncomputable def into {D : Set ℕ} {e : Pr → WithTop ℕ} (hd : 0 ∉ D)
    (fit : fits D e) : box e →+* lim D :=
  (RingHom.pi (assemble hd fit)).codRestrict (lim D) (assembled hd fit)

private lemma dropSelf {n : ℕ} (x : ZMod n) : drop (dvd_refl n) x = x := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x; exact map_intCast _ _

private lemma pureVal {D : Set ℕ} {e : Pr → WithTop ℕ} (hd : 0 ∉ D) (fit : fits D e)
    (p : Pr) (k : ℕ) (h : (k : WithTop ℕ) ≤ e p) (x : box e) :
    assemble hd fit ⟨p.val ^ k, pureMem fit p k h⟩ x = readPow p k h x := by
  let d : deg D := ⟨p.val ^ k, pureMem fit p k h⟩
  have nd : d.val ≠ 0 := pow_ne_zero k p.property.ne_zero
  let j := d.val.factorization p.val
  have eq : j = k := by simp [j, d, p.property.factorization_pow]
  have le : k ≤ j := eq.ge
  have hj : (j : WithTop ℕ) ≤ e p := (fit _ nd).mp d.property p
  have a := component hd fit d p x
  change drop (Nat.ordProj_dvd d.val p.val) (assemble hd fit d x) = readPow p j hj x at a
  have b := congrArg (drop (pow_dvd_pow p.val le)) a
  rw [dropDrop, rcompat p le hj h] at b; exact (dropSelf _).symm.trans b

private noncomputable def peval {D : Set ℕ} {e : Pr → WithTop ℕ} (fit : fits D e) (p : Pr)
    (k : ℕ) (h : (k : WithTop ℕ) ≤ e p) : lim D →+* ZMod (p.val ^ k) :=
  ev ⟨_, pureMem fit p k h⟩

private noncomputable def restore {D : Set ℕ} {e : Pr → WithTop ℕ} (fit : fits D e)
    (y : lim D) : box e :=
  (fun a => peval fit a.val.1 a.val.2 (le_of_eq a.property.symm) y, fun q =>
    let p := q.val
    let h (k : ℕ) : (k : WithTop ℕ) ≤ e p := q.property.symm ▸ le_top
    let f (k : ℕ) : lim D →+* ZMod (p.val ^ k) := peval fit p k (h k)
    PadicInt.lift (f := f)
      (fun a b le =>
        RingHom.ext
          (fun z =>
            z.property ⟨_, pureMem fit p a (h a)⟩ ⟨_, pureMem fit p b (h b)⟩
              (pow_dvd_pow p.val le)))
      y)

private lemma restoreVal {D : Set ℕ} {e : Pr → WithTop ℕ} (fit : fits D e) (p : Pr)
    (k : ℕ) (h : (k : WithTop ℕ) ≤ e p) (y : lim D) :
    readPow p k h (restore fit y) = peval fit p k h y := by
  rcases eq_or_ne (e p) ⊤ with ht | hn
  · rw [rinf p ht]
    exact
      DFunLike.congr_fun
        (PadicInt.lift_spec (p := p.val) (f := fun j => peval fit p j (ht.symm ▸ le_top))
          _ k)
        y
  · let b := (e p).untop hn
    have hb : e p = (↑b : WithTop ℕ) := (WithTop.coe_untop ..).symm
    have le : k ≤ b := by rw [hb] at h; exact_mod_cast h
    rw [rfin p b hb k h le]
    exact
      y.property ⟨_, pureMem fit p k h⟩ ⟨_, pureMem fit p b (le_of_eq hb.symm)⟩
        (pow_dvd_pow p.val le)

private lemma limitIso {D : Set ℕ} {e : Pr → WithTop ℕ} (hd : 0 ∉ D) (fit : fits D e) :
    ∃ L : box e ≃ₜ+ lim D, ∀ (x : box e) (d : deg D), (L x).val d = assemble hd fit d x := by
  let f := into hd fit
  have val (x : box e) (d : deg D) : (f x).val d = assemble hd fit d x := rfl
  have right (y : lim D) : f (restore fit y) = y := by
    apply Subtype.ext; funext d
    have nd : d.val ≠ 0 := fun eq => hd (eq ▸ d.property)
    apply (ZMod.equivPi d.val nd).injective; funext a
    let p : Pr := ⟨a.val, Nat.prime_of_mem_primeFactors a.property⟩; rw [crt, crt, val]
    change drop (Nat.ordProj_dvd d.val p.val) _ = _
    rw [component hd fit d p, restoreVal]
    exact (y.property _ d (Nat.ordProj_dvd d.val p.val)).symm
  have inj : Function.Injective f := by
    intro x y same
    have comp (p : Pr) (k : ℕ) (h : (k : WithTop ℕ) ≤ e p) :
      readPow p k h x = readPow p k h y := by
      rw [← pureVal hd fit, ← pureVal hd fit]
      exact congrArg (fun z : lim D => z.val ⟨_, pureMem fit p k h⟩) same
    apply Prod.ext
    · funext a; let p := a.val.1; let b := a.val.2
      have h := comp p b (le_of_eq a.property.symm)
      rw [rfin p b a.property _ _ le_rfl, rfin p b a.property _ _ le_rfl, dropSelf,
        dropSelf] at h
      exact h
    · funext q; apply PadicInt.ext_of_toZModPow.mp; intro k
      have h := comp q.val k (by rw [q.property]; exact le_top)
      rwa [rinf _ q.property, rinf _ q.property] at h
  have cont : Continuous f := by
    apply Continuous.subtype_mk; apply continuous_pi
    intro d; have nd : d.val ≠ 0 := fun eq => hd (eq ▸ d.property)
    change
      Continuous
        (fun x : box e =>
          (ZMod.equivPi d.val nd).symm
            (fun a =>
              readPow (⟨a.val, Nat.prime_of_mem_primeFactors a.property⟩ : Pr) _ _ x))
    apply Continuous.comp continuous_of_discreteTopology
    exact continuous_pi (fun _ => contR ..)
  let F := AddEquiv.ofBijective f.toAddMonoidHom ⟨inj, fun y => ⟨restore fit y, right y⟩⟩
  have ic := cont.continuous_symm_of_equiv_compact_to_t2 (f := F.toEquiv)
  exact ⟨{ F with continuous_toFun := cont, continuous_invFun := ic }, val⟩

private noncomputable def red {G : Type*} [AddCommGroup G] (v : G →+ ℤ) (d : ℕ) :
    G →+ ZMod d :=
  (Int.castAddHom _).comp v

private lemma redmem {G : Type*} [AddCommGroup G] (v : G →+ ℤ) (d : ℕ) (x : G) :
    x ∈ (red v d).ker ↔ (d : ℤ) ∣ v x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd ..

private lemma orderN {G : Type*} [AddCommGroup G] (v : G →+ ℤ)
    (sur : Function.Surjective v) (a b : ℕ) : (red v b).ker ≤ (red v a).ker ↔ a ∣ b := by
  refine
    ⟨?_, fun hab x hx =>
      (redmem ..).mpr ((Int.natCast_dvd_natCast.mpr hab).trans ((redmem ..).mp hx))⟩
  intro le; obtain ⟨z, hz⟩ := sur b
  exact
    Int.natCast_dvd_natCast.mp
      (hz ▸ (redmem ..).mp (le ((redmem ..).mpr (hz ▸ dvd_refl _))))

private lemma infN {G : Type*} [AddCommGroup G] (v : G →+ ℤ) (a b : ℕ) :
    (red v (a.lcm b)).ker = (red v a).ker ⊓ (red v b).ker := by
  ext x
  change x ∈ (red v (a.lcm b)).ker ↔ x ∈ (red v a).ker ∧ x ∈ (red v b).ker
  simp only [redmem, Int.ofNat_dvd_left, Nat.lcm_dvd_iff]

private lemma norms {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (v : Additive Kˣ →+ ℤ) (sur : Function.Surjective v) (d : ℕ)
    (degree : Module.finrank K L = d) :
    let N := (Units.map (Algebra.norm K (S := L))).range.toAddSubgroup
    v.ker ≤ N → N ≤ (red v d).ker → N = (red v d).ker := by
  intro N units le; apply le_antisymm le; intro x hx; obtain ⟨k, hk⟩ := (redmem ..).mp hx
  obtain ⟨a, ha⟩ := sur k
  have base : d • a ∈ N := by
    refine ⟨Units.map (algebraMap K L).toMonoidHom a.toMul, Units.ext ?_⟩
    change Algebra.norm K ((algebraMap K L) a.toMul.val) = a.toMul.val ^ d
    rw [Algebra.norm_algebraMap, degree]
  have u : x - d • a ∈ v.ker := by
    change v (x - d • a) = 0
    rw [map_sub, map_nsmul, ha, hk, nsmul_eq_mul, sub_self]
  exact sub_add_cancel x (d • a) ▸ N.add_mem (units u) base

private lemma familyD {G : Type*} [AddCommGroup G] (v : G →+ ℤ)
    (sur : Function.Surjective v) (F : Set (AddSubgroup G)) (non : F.Nonempty)
    (within : ∀ U ∈ F, ∃ d : ℕ, d ≠ 0 ∧ U = (red v d).ker)
    (up : ∀ U ∈ F, ∀ d : ℕ, d ≠ 0 → U ≤ (red v d).ker → (red v d).ker ∈ F)
    (meet : ∀ U ∈ F, ∀ V ∈ F, U ⊓ V ∈ F) : closedD {d | d ≠ 0 ∧ (red v d).ker ∈ F} := by
  obtain ⟨U, u⟩ := non; obtain ⟨a, _, rfl⟩ := within U u
  exact
    ⟨fun h => h.1 rfl,
      ⟨one_ne_zero, up _ u 1 one_ne_zero ((orderN v sur 1 a).mpr (one_dvd _))⟩,
      fun c b dv hb =>
      ⟨fun eq => hb.1 (by simpa [eq] using dv),
        up _ hb.2 c (fun eq => hb.1 (by simpa [eq] using dv))
          ((orderN v sur c b).mpr dv)⟩,
      fun a ha b hb => ⟨Nat.lcm_ne_zero ha.1 hb.1, infN v a b ▸ meet _ ha.2 _ hb.2⟩⟩

private lemma cofinal {G : Type*} [AddCommGroup G] (v : G →+ ℤ)
    (sur : Function.Surjective v) {D : Set ℕ} {e : Pr → WithTop ℕ} (cls : closedD D)
    (fit : fits D e) :
    (∀ d : ℕ, d ≠ 0 → ∃ b ∈ D, (red v b).ker ≤ (red v d).ker) ↔ ∀ p, e p = ⊤ := by
  constructor
  · intro hf p; by_contra hn; let n := (e p).untop hn
    have eq : e p = (↑n : WithTop ℕ) := (WithTop.coe_untop ..).symm
    obtain ⟨b, mem, le⟩ := hf (p.val ^ (n + 1)) (pow_ne_zero _ p.property.ne_zero)
    have inc := cls.2.2.1 _ _ ((orderN v sur _ _).mp le) mem
    have bd := (fit _ (pow_ne_zero _ p.property.ne_zero)).mp inc p
    rw [eq, p.property.factorization_pow, Finsupp.single_eq_same] at bd
    exact Nat.not_succ_le_self _ (by exact_mod_cast bd)
  · intro full d hd; exact ⟨d, (fit _ hd).mpr (fun p => full p ▸ le_top), le_rfl⟩

private lemma singleTower {G : Type*} [AddCommGroup G] (v : G →+ ℤ)
    (sur : Function.Surjective v) (p : Pr) :
    (⨅ k : ℕ, (red v (p.val ^ k)).ker) = v.ker ∧
      ∀ q : Pr, q ≠ p → ∀ k : ℕ, ¬(red v (p.val ^ k)).ker ≤ (red v q.val).ker := by
  constructor
  · ext x; rw [AddSubgroup.mem_iInf]; change _ ↔ v x = 0
    refine ⟨?_, fun z k => (redmem ..).mpr (z ▸ dvd_zero _)⟩; intro h; by_contra ne
    obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt (v x).natAbs p.property.one_lt
    exact
      lt.not_ge
        (Nat.le_of_dvd (Int.natAbs_pos.mpr ne)
          (Int.ofNat_dvd_left.mp ((redmem ..).mp (h k))))
  · intro q ne k le; have div := q.property.dvd_of_dvd_pow ((orderN v sur _ _).mp le)
    exact ne (Subtype.ext ((p.property.dvd_iff_eq q.property.ne_one).mp div).symm)

private lemma readableKernel {G : Type*} [AddCommGroup G] (v : G →+ ℤ) {D : Set ℕ}
    {e : Pr → WithTop ℕ} (hd : 0 ∉ D) (fit : fits D e) (x : G) :
    (∀ d : deg D, red v d.val x = 0) ↔
      ∀ (p : Pr) (k : ℕ), (k : WithTop ℕ) ≤ e p → (p.val ^ k : ℕ) ∣ (v x).natAbs := by
  constructor
  · intro mem p k h
    exact Int.ofNat_dvd_left.mp ((redmem ..).mp (mem ⟨_, pureMem fit p k h⟩))
  · intro h d; apply (redmem ..).mpr; rw [Int.ofNat_dvd_left]
    have nd : d.val ≠ 0 := fun eq => hd (eq ▸ d.property)
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr; intro p i pp dv; let q : Pr := ⟨p, pp⟩
    have le : i ≤ d.val.factorization p := by
      have f := (Nat.factorization_le_iff_dvd (pow_ne_zero _ pp.ne_zero) nd).mpr dv p
      simpa [pp.factorization_pow] using f
    exact
      h q i
        (le_trans
          (by exact_mod_cast le : (i : WithTop ℕ) ≤ (d.val.factorization p : WithTop ℕ))
          ((fit _ nd).mp d.property q))

private lemma fromBounds (e : Pr → WithTop ℕ) :
    closedD {d : ℕ | d ≠ 0 ∧ ∀ p : Pr, (d.factorization p.val : WithTop ℕ) ≤ e p} := by
  refine ⟨fun h => h.1 rfl, ⟨one_ne_zero, fun _ => by simp⟩, ?_, ?_⟩
  · intro a b dv mem; have ha : a ≠ 0 := fun eq => mem.1 (by simpa [eq] using dv)
    refine ⟨ha, fun p => le_trans ?_ (mem.2 p)⟩
    exact_mod_cast (Nat.factorization_le_iff_dvd ha mem.1).mpr dv p.val
  · intro a ha b hb; refine ⟨Nat.lcm_ne_zero ha.1 hb.1, fun p => ?_⟩
    rw [Nat.factorization_lcm ha.1 hb.1, Finsupp.sup_apply]
    exact max_le (ha.2 p) (hb.2 p)

private lemma wholeKernel {G : Type*} [AddCommGroup G] (v : G →+ ℤ)
    (sur : Function.Surjective v) : (⨅ d : ℕ+, (red v d.val).ker) = v.ker := by
  ext x
  rw [AddSubgroup.mem_iInf]
  refine
    ⟨fun h => ?_, fun h d =>
      (redmem ..).mpr (show (d.val : ℤ) ∣ v x from (show v x = 0 from h) ▸ dvd_zero _)⟩
  let p : Pr := ⟨2, Nat.prime_two⟩; rw [← (singleTower v sur p).1, AddSubgroup.mem_iInf]
  exact fun k => h ⟨p.val ^ k, pow_pos p.property.pos _⟩

/-- **Which families of unramified norms detect every degree?**
Let $v\colon K^\times\to\mathbb Z$ be a surjective valuation, and for each $d\ge1$ let $L_d/K$ have
degree $d$ with norm group $N_d$. Assume that every unit is a norm from each $L_d$, and that
$d\mid v(x)$ for every $x\in N_d$. Then $N_d=\{x: d\mid v(x)\}$, and $K^\times/N_d\cong\mathbb Z/d$
via $v$. Nonempty families of their norm groups closed under intersections and passage to larger
unramified norm groups are classified by one exponent bound per prime, finite or infinite. The
compatible residues form a topological product: a cyclic prime-power group at a finite bound and the
prime-adic integers at an infinite bound. The kernel consists of elements whose valuation is
divisible by every permitted prime power. Cofinality among unramified norm groups requires every
bound to be infinite. A single prime-power tower has the same intersection, the units, as the full
family but misses each other prime degree.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter III, Remark 5.2, p. 115, and Step 5, p. 116. Milne proves the two hypotheses for
unramified extensions; the classification, inverse limit and kernel are deduced from them here. -/
public theorem unramified_norm_families_supernatural_degrees (K : Type) [Field K]
    (L : ℕ+ → Type) [∀ d, Field (L d)] [∀ d, Algebra K (L d)]
    [∀ d, FiniteDimensional K (L d)] (degree : ∀ d, Module.finrank K (L d) = d.val)
    (v : Additive Kˣ →+ ℤ) (sur : Function.Surjective v) :
    let G := Additive Kˣ
    let N (d : ℕ+) := (Units.map (Algebra.norm K (S := L d))).range.toAddSubgroup
    (∀ d, v.ker ≤ N d) →
      (∀ (d : ℕ+) (x : G), x ∈ N d → (d.val : ℤ) ∣ v x) →
        ∀ F : Set (AddSubgroup G),
          F.Nonempty →
            (∀ U ∈ F, ∃ d : ℕ+, U = N d) →
              (∀ U ∈ F, ∀ d : ℕ+, U ≤ N d → N d ∈ F) →
                (∀ U ∈ F, ∀ V ∈ F, U ⊓ V ∈ F) →
                  let D : Set ℕ := {n | ∃ hn : 0 < n, N ⟨n, hn⟩ ∈ F}
                  let P := Nat.Primes
                  let _normFamilyPrimes (p : P) : Fact p.val.Prime := ⟨p.property⟩
                  (∀ d : ℕ+, ∀ x : G, x ∈ N d ↔ (d.val : ℤ) ∣ v x) ∧
                    (∀ d : ℕ+,
                        ∃ Q : (G ⧸ N d) ≃+ ZMod d.val,
                          ∀ x : G, Q (QuotientAddGroup.mk x) = (v x : ZMod d.val)) ∧
                      (∃! e : P → WithTop ℕ,
                          ∀ d : ℕ,
                            d ≠ 0 →
                              (d ∈ D ↔
                                ∀ p : P, (d.factorization p.val : WithTop ℕ) ≤ e p)) ∧
                        (∀ e : P → WithTop ℕ,
                            let A : Set ℕ :=
                              {d |
                                d ≠ 0 ∧
                                  ∀ p : P, (d.factorization p.val : WithTop ℕ) ≤ e p}
                            1 ∈ A ∧
                              (∀ a b : ℕ, a ∣ b → b ∈ A → a ∈ A) ∧
                                ∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ∈ A) ∧
                          (∀ e : P → WithTop ℕ,
                              (∀ d : ℕ,
                                  d ≠ 0 →
                                    (d ∈ D ↔
                                      ∀ p : P,
                                        (d.factorization p.val : WithTop ℕ) ≤ e p)) →
                                let B :=
                                  ((a : { a : P × ℕ // e a.1 = (a.2 : WithTop ℕ) }) →
                                      ZMod (a.val.1.val ^ a.val.2)) ×
                                    ((q : { p : P // e p = ⊤ }) → ℤ_[q.val.val])
                                (∃ T : Subring ((d : D) → ZMod d.val),
                                    (∀ x,
                                        x ∈ T ↔
                                          ∀ (a b : D) (h : a.val ∣ b.val),
                                            ZMod.castHom h (ZMod a.val) (x b) = x a) ∧
                                      Nonempty (B ≃ₜ+ T) ∧
                                        ∃ c : G →+ T,
                                          (∀ (x : G) (d : D),
                                              (c x).val d = (v x : ZMod d.val)) ∧
                                            ∀ x : G,
                                              c x = 0 ↔
                                                ∀ (p : P) (k : ℕ),
                                                  (k : WithTop ℕ) ≤ e p →
                                                    p.val ^ k ∣ (v x).natAbs) ∧
                                  ((∀ d : ℕ+, ∃ U ∈ F, U ≤ N d) ↔ ∀ p, e p = ⊤)) ∧
                            (⨅ d : ℕ+, N d) = v.ker ∧
                              ∀ p : P,
                                (⨅ k : ℕ, N ⟨p.val ^ k, pow_pos p.property.pos _⟩) =
                                    v.ker ∧
                                  ∀ q : P,
                                    q ≠ p →
                                      ∀ k : ℕ,
                                        ¬N ⟨p.val ^ k, pow_pos p.property.pos _⟩ ≤
                                            N ⟨q.val, q.property.pos⟩ := by
  intro G N unit valid F non within up meet D P _normFamilyPrimes
  have eq (d : ℕ+) : N d = (red v d.val).ker :=
    norms v sur _ (degree d) (unit d) (fun x h => (redmem ..).mpr (valid d x h))
  have aliasD : D = {d : ℕ | d ≠ 0 ∧ (red v d).ker ∈ F} := by
    ext d; constructor
    · rintro ⟨hd, m⟩; exact ⟨hd.ne', eq ⟨d, hd⟩ ▸ m⟩
    · rintro ⟨hd, m⟩
      exact ⟨Nat.pos_of_ne_zero hd, (eq ⟨d, Nat.pos_of_ne_zero hd⟩).symm ▸ m⟩
  have cls : closedD D := by
    rw [aliasD]; apply familyD v sur F non _ _ meet
    · intro U h; obtain ⟨d, rfl⟩ := within U h; exact ⟨d.val, d.property.ne', eq d⟩
    · intro U h d hd le; let a : ℕ+ := ⟨d, Nat.pos_of_ne_zero hd⟩
      change U ≤ (red v a.val).ker at le; change (red v a.val).ker ∈ F
      rw [← eq a] at le ⊢; exact up _ h a le
  refine
    ⟨fun d x => (eq d ▸ redmem v d.val x), ?_, bounds cls, fun e => (fromBounds e).2, ?_,
      ?_, ?_⟩
  · intro d; rw [eq d]; let f := red v d.val
    have fs : Function.Surjective f := ZMod.intCast_surjective.comp sur
    exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f fs, fun _ => rfl⟩
  · intro e fit B; obtain ⟨Z, _⟩ := limitIso cls.1 fit
    let c : G →+ lim D := ((Int.castAddHom (lim D)).comp v)
    refine ⟨⟨lim D, fun _ => Iff.rfl, ⟨Z⟩, c, fun _ _ => rfl, ?_⟩, ?_⟩
    · intro x; rw [← readableKernel v cls.1 fit]
      exact
        ⟨fun h d => congrArg (fun y : lim D => y.val d) h, fun h =>
          Subtype.ext (funext h)⟩
    · rw [← cofinal v sur cls fit]; constructor
      · intro h d hd; let a : ℕ+ := ⟨d, Nat.pos_of_ne_zero hd⟩; obtain ⟨U, hU, le⟩ := h a
        obtain ⟨b, rfl⟩ := within U hU; exact ⟨b.val, ⟨b.property, hU⟩, eq b ▸ eq a ▸ le⟩
      · intro h d; obtain ⟨b, ⟨hb, hF⟩, le⟩ := h d.val d.property.ne'
        exact ⟨N ⟨b, hb⟩, hF, (eq ⟨b, hb⟩).symm ▸ (eq d).symm ▸ le⟩
  · simp only [eq]; exact wholeKernel v sur
  · rw [show N = (fun d : ℕ+ => (red v d.val).ker) from funext eq]
    exact singleTower v sur


end ZMod
