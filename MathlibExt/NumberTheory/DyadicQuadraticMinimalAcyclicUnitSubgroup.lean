/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Tactic

/-!
# The dyadic logarithm lattice in the square-root-of-two extension
-/

namespace PadicInt
open Module IsLocalRing
private instance acyclicUnitsTwoPrime : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

private abbrev A :=
  ℤ_[2]

private abbrev B :=
  QuadraticAlgebra A 2 0

private noncomputable abbrev I : Ideal B :=
  Ideal.span { 2 }

private noncomputable abbrev π : A →+* ZMod 2 :=
  PadicInt.toZMod

private lemma completeTwo : IsAdicComplete I B := by
  let J := maximalIdeal A
  have h : I = J.map (algebraMap A B) := by
    rw [show J = Ideal.span {(2 : A)} from PadicInt.maximalIdeal_eq_span_p,
      Ideal.map_span, Set.image_singleton, map_ofNat]
  rw [h]; apply (IsAdicComplete.map_algebraMap_iff J B).mpr
  apply (AdicCompletion.of_bijective_iff (I := J) (M := B)).mp
  let E := (QuadraticAlgebra.basis (2 : A) 0).equivFun
  let F := (AdicCompletion.congr J E).trans (AdicCompletion.piEquivFin J 2)
  have act (s : B) (i : Fin 2) :
    F (AdicCompletion.of J B s) i = AdicCompletion.of J A (E s i) := by
    change AdicCompletion.piEquivOfFintype J _ (AdicCompletion.congr J E _) i = _
    simp only [AdicCompletion.piEquivOfFintype_apply, AdicCompletion.congr_apply,
      AdicCompletion.map_of, AdicCompletion.pi, LinearMap.pi_apply, LinearMap.proj_apply]
    rfl
  let T := Equiv.ofBijective (AdicCompletion.of J A) (AdicCompletion.of_bijective J A)
  let e :=
    E.toEquiv.trans ((Equiv.piCongrRight (fun _ : Fin 2 => T)).trans F.symm.toEquiv)
  have eq : (AdicCompletion.of J B : B → _) = e := by
    funext x; apply F.injective
    change F _ = F (F.symm _); rw [F.apply_symm_apply]; funext i; exact act x i
  rw [eq]; exact e.bijective

private local instance deepUnitsAdicComplete : IsAdicComplete I B :=
  completeTwo

private abbrev rel (n : ℕ) (x y : B) :=
  (2 : B) ^ n ∣ x - y

private lemma modEq (n : ℕ) (x y : B) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule B B)] ↔ rel n x y := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top,
    show I ^ n = Ideal.span {(2 : B) ^ n} from Ideal.span_singleton_pow ..,
    Ideal.mem_span_singleton]

private lemma monot {a b : B} {n m : ℕ} (h : n ≤ m) (r : rel m a b) : rel n a b :=
  (pow_dvd_pow (2 : B) h).trans r

private lemma transR {a b c : B} {n : ℕ} (h : rel n a b) (k : rel n b c) : rel n a c :=
  (modEq ..).mp (((modEq ..).mpr h).trans ((modEq ..).mpr k))

private lemma symR {a b : B} {n : ℕ} (h : rel n a b) : rel n b a :=
  (modEq ..).mp ((modEq ..).mpr h).symm

private lemma chain (f : ℕ → B) (h : ∀ i, rel (i + 1) (f i) (f (i + 1))) :
    ∃ x : B, ∀ i, rel (i + 1) (f i) x := by
  have step {m n : ℕ} (le : m ≤ n) : rel (m + 1) (f m) (f n) := by
    induction n, le using Nat.le_induction with
    | base => simp [rel]
    | succ k le ih => exact transR ih (monot (by omega) (h k))
  obtain ⟨x, hx⟩ :=
    IsPrecomplete.prec (I := I) (M := B) inferInstance (f := f)
      (fun h => (modEq ..).mpr (monot (Nat.le_succ _) (step h)))
  exact ⟨x, fun i => transR (h i) ((modEq ..).mp (hx (i + 1)))⟩

private lemma uniqueR {x y : B} (h : ∀ i, rel (i + 1) x y) : x = y :=
  IsHausdorff.eq_iff_smodEq.mpr (fun n => (modEq n _ _).mpr (monot (Nat.le_succ _) (h n)))

private noncomputable def seq (r : ℕ) (x : B) : ℕ → B
  | 0 => x
  | j + 1 =>
    let y := seq r x j
    y + 2 ^ (r + j - 1) * y ^ 2

private lemma approx (r : ℕ) (hr : 2 ≤ r) (x : B) :
    ∃ z : B, ∀ j, rel (j + 1) (seq r x j) z :=
  chain _
    (fun j => by
      change (2 : B) ^ (j + 1) ∣ seq r x j - (seq r x j + _)
      rw [sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _))

private noncomputable def logC (r : ℕ) (hr : 2 ≤ r) (x : B) : B :=
  (approx r hr x).choose

private lemma logSpec (r : ℕ) (hr : 2 ≤ r) (x : B) (j : ℕ) :
    rel (j + 1) (seq r x j) (logC r hr x) :=
  (approx r hr x).choose_spec j

private lemma improve (r k : ℕ) (hr : 2 ≤ r) {x y : B} (h : rel k x y) :
    rel (k + 1) (logC r hr x - logC r hr y) (x - y) := by
  have step (j : ℕ) : rel (k + 1) (seq r x j - seq r y j) (x - y) := by
    induction j with
    | zero => simp [rel, seq]
    | succ j ih =>
      let a := seq r x j; let b := seq r y j
      have ab : (2 : B) ^ k ∣ a - b := by
        obtain ⟨u, hu⟩ := monot (Nat.le_succ k) ih
        obtain ⟨v, hv⟩ := h; exact ⟨u + v, by linear_combination hu + hv⟩
      obtain ⟨c, hc⟩ := ab; obtain ⟨u, hu⟩ := ih; have le : 1 ≤ r + j - 1 := by omega
      obtain ⟨w, hw⟩ : (2 : B) ∣ 2 ^ (r + j - 1) := dvd_pow_self _ (by omega)
      refine ⟨u + w * c * (a + b), ?_⟩
      change (a + 2 ^ (r + j - 1) * a ^ 2) - (b + 2 ^ (r + j - 1) * b ^ 2) - (x - y) = _
      rw [hw, pow_succ]; change a - b - (x - y) = 2 ^ k * 2 * u at hu
      linear_combination hu + 2 * w * (a + b) * hc
  obtain ⟨u, hu⟩ := logSpec r hr x k; obtain ⟨v, hv⟩ := logSpec r hr y k
  obtain ⟨w, hw⟩ := step k; exact ⟨w - u + v, by linear_combination hw - hu + hv⟩

private lemma bij (r : ℕ) (hr : 2 ≤ r) : Function.Bijective (logC r hr) := by
  let f := logC r hr; constructor
  · intro x y eq
    have h (k : ℕ) : rel k x y := by
      induction k with
      | zero => simp [rel]
      | succ j ih =>
        have p := improve r j hr ih; change f x = f y at eq
        change _ ∣ f x - f y - (x - y) at p; rwa [eq, sub_self, zero_sub, dvd_neg] at p
    exact uniqueR (fun k => h _)
  · intro y; let a : ℕ → B := Nat.rec 0 (fun _ z => z + (y - f z))
    have nxt (k : ℕ) : a (k + 1) = a k + (y - f (a k)) := rfl
    have err (k : ℕ) : rel k y (f (a k)) := by
      induction k with
      | zero => simp [rel]
      | succ k
        ih =>
        have d : rel k (a (k + 1)) (a k) := by
          rw [nxt]
          change _ ∣ a k + (y - f (a k)) - a k; rwa [add_sub_cancel_left]
        obtain ⟨c, hc⟩ := improve r k hr d; refine ⟨-c, ?_⟩
        change f (a (k + 1)) - f (a k) - (a (k + 1) - a k) = _ at hc
        rw [show a (k + 1) - a k = y - f (a k) by
        rw [nxt, add_sub_cancel_left]] at hc
        linear_combination -hc
    obtain ⟨x, hx⟩ :=
      chain (fun i => a (i + 1))
        (fun i => by
          change _ ∣ a (i + 1) - a (i + 1 + 1)
          rw [nxt (i + 1), sub_add_cancel_left, dvd_neg]; exact err (i + 1))
    refine ⟨x, uniqueR (fun i => ?_)⟩
    obtain ⟨u, hu⟩ := hx i
    obtain ⟨v, hv⟩ := monot (Nat.le_succ _) (improve r (i + 1) hr (hx i))
    obtain ⟨w, hw⟩ := err (i + 1); refine ⟨-u - v - w, ?_⟩
    linear_combination -hu - hv - hw

private noncomputable abbrev circ (r : ℕ) (x y : B) :=
  x + y + (2 : B) ^ r * x * y

private lemma powPred (n : ℕ) (hn : 0 < n) : (2 : B) ^ n = 2 * 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, pow_succ, mul_comm]

private lemma addSeq (r : ℕ) (hr : 2 ≤ r) (x y : B) (k : ℕ) :
    seq r (circ r x y) k = circ (r + k) (seq r x k) (seq r y k) := by
  induction k with
  | zero => simp [seq]
  | succ k ih =>
    let a := seq r x k; let b := seq r y k; let c := (2 : B) ^ (r + k - 1)
    have h0 : (2 : B) ^ (r + k) = 2 * c := powPred _ (by omega)
    have h1 : (2 : B) ^ (r + (k + 1)) = 4 * c := by
      rw [← Nat.add_assoc, pow_succ, h0]
      ring
    simp only [seq, ih, circ]
    change
      _ =
        a + c * a ^ 2 + (b + c * b ^ 2) +
          2 ^ (r + (k + 1)) * (a + c * a ^ 2) * (b + c * b ^ 2)
    rw [h0, h1]; change (a + b + 2 * c * a * b) + c * (a + b + 2 * c * a * b) ^ 2 = _
    ring

private lemma addLog (r : ℕ) (hr : 2 ≤ r) (x y : B) :
    logC r hr (circ r x y) = logC r hr x + logC r hr y := by
  apply uniqueR; intro j; obtain ⟨a, ha⟩ := logSpec r hr x j
  obtain ⟨b, hb⟩ := logSpec r hr y j; obtain ⟨c, hc⟩ := logSpec r hr (circ r x y) j
  rw [addSeq r hr] at hc
  obtain ⟨d, hd⟩ : (2 : B) ^ (j + 1) ∣ 2 ^ (r + j) := pow_dvd_pow _ (by omega)
  dsimp only [circ] at hc; rw [hd] at hc
  exact ⟨a + b - c + d * seq r x j * seq r y j, by linear_combination ha + hb - hc⟩

private lemma conjugateLog (r : ℕ) (hr : 2 ≤ r) (x : B) :
    logC r hr (star x) = star (logC r hr x) := by
  let s : B →+* B := QuadraticAlgebra.starAlgEquiv.toRingHom
  have eq (k : ℕ) : seq r (s x) k = s (seq r x k) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [seq, ih, map_add, map_pow, map_mul, map_ofNat]
  apply uniqueR; intro k; apply transR (symR (logSpec r hr _ k))
  obtain ⟨a, ha⟩ := logSpec r hr x k; refine ⟨s a, ?_⟩
  change seq r (s x) k - s (logC r hr x) = _
  rw [eq, ← map_sub, ha, map_mul, map_pow, map_ofNat]

private lemma twoScale (k : ℕ) (x : B) : (2 : B) ^ k * x = (2 : A) ^ k • x := by
  rw [Algebra.smul_def, map_pow, map_ofNat]

private lemma cancel (k : ℕ) {x y : B} (e : (2 : B) ^ k * x = 2 ^ k * y) : x = y := by
  rw [twoScale, twoScale] at e
  apply QuadraticAlgebra.ext <;>
    apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (2 : A) ≠ 0))
  · exact congrArg QuadraticAlgebra.re e
  · exact congrArg QuadraticAlgebra.im e

private lemma parZero (x : A) : π x = 0 ↔ (2 : A) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  rfl

private lemma goodUnit (r : ℕ) (hr : 2 ≤ r) (x : B) : IsUnit (1 + 2 ^ r * x) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  have h : π (QuadraticAlgebra.norm (1 + (2 : B) ^ r * x)) = 1 := by
    rw [twoScale]
    suffices π (QuadraticAlgebra.re (1 : B)) = 1 by
      simpa [QuadraticAlgebra.norm_def, map_ofNat, show (2 : ZMod 2) = 0 by decide,
        zero_pow (by omega : r ≠ 0)] using this
    exact map_one π
  by_contra nu
  have mem : QuadraticAlgebra.norm (1 + (2 : B) ^ r * x) ∈ maximalIdeal A := nu
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, h] at mem; exact one_ne_zero mem

private noncomputable def deep (r : ℕ) : Subgroup Bˣ
    where
  carrier := {u | (2 : B) ^ r ∣ u.val - 1}
  one_mem' := by simp
  mul_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩; refine ⟨a * v.val + b, ?_⟩
    change u.val * v.val - 1 = _; linear_combination v.val * ha + hb
  inv_mem' := by
    rintro u ⟨a, ha⟩; refine ⟨-a * u.inv, ?_⟩; change u.inv - 1 = _
    linear_combination -u.inv * ha + u.val_inv

private lemma chart (r : ℕ) (hr : 2 ≤ r) :
    ∃ E : B ≃ deep r,
      (∀ x, ((E x).val).val = 1 + 2 ^ r * x) ∧ ∀ x y, E (circ r x y) = E x * E y := by
  let f (x : B) : deep r := ⟨(goodUnit r hr x).unit, ⟨x, add_sub_cancel_left ..⟩⟩
  have bi : Function.Bijective f := by
    constructor
    · intro x y eq; apply cancel r
      exact add_left_cancel (congrArg (fun u : deep r => u.val.val) eq)
    · intro u; obtain ⟨x, h⟩ := u.property; refine ⟨x, Subtype.ext (Units.ext ?_)⟩
      change 1 + 2 ^ r * x = u.val.val; linear_combination -h
  refine ⟨Equiv.ofBijective f bi, fun _ => rfl, fun x y => Subtype.ext (Units.ext ?_)⟩
  change 1 + 2 ^ r * (x + y + 2 ^ r * x * y) = (1 + 2 ^ r * x) * (1 + 2 ^ r * y); ring

private lemma logIso (r : ℕ) (hr : 2 ≤ r) :
    ∃ E : Additive (deep r) ≃+ B,
      (∀ (u : deep r) (x : B),
          u.val.val = 1 + 2 ^ r * x → E (Additive.ofMul u) = logC r hr x) ∧
        ∀ u : deep r,
          ∀ k : ℕ,
            ∃ y : B,
              u.val.val ^ (2 ^ k) = 1 + 2 ^ (r + k) * y ∧
                rel (k + 1) y (E (Additive.ofMul u)) := by
  obtain ⟨f, hf, hm⟩ := chart r hr
  let h (u : Additive (deep r)) := logC r hr (f.symm u.toMul)
  let e := f.symm.trans (Equiv.ofBijective _ (bij r hr))
  let E : Additive (deep r) ≃+ B :=
    { toEquiv := Additive.toMul.trans e,
      map_add' := by
        intro x y; change logC r hr (f.symm (x.toMul * y.toMul)) = _
        obtain ⟨a, ha⟩ := f.surjective x.toMul; obtain ⟨b, hb⟩ := f.surjective y.toMul
        change _ = logC r hr (f.symm x.toMul) + logC r hr (f.symm y.toMul)
        rw [← ha, ← hb, ← hm, f.symm_apply_apply, f.symm_apply_apply, f.symm_apply_apply,
          addLog] }
  have val (x : B) : E (Additive.ofMul (f x)) = logC r hr x := by
    change logC r hr (f.symm (f x)) = _; rw [f.symm_apply_apply]
  refine ⟨E, ?_, ?_⟩
  · intro u x hx; have eq : u = f x := Subtype.ext (Units.ext (hx.trans (hf x).symm))
    rw [eq, val]
  · intro u k; obtain ⟨x, rfl⟩ := f.surjective u
    refine ⟨seq r x k, ?_, val x ▸ logSpec r hr x k⟩; rw [hf]
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      rw [pow_succ 2 k, pow_mul, ih]
      have e : (2 : B) ^ (r + k) = 2 * 2 ^ (r + k - 1) := powPred _ (by omega)
      simp only [seq, ← Nat.add_assoc, pow_succ (2 : B) (r + k), e]; ring

private abbrev P :=
  A × A

private abbrev C₂ :=
  Multiplicative (ZMod 2)

private abbrev t : C₂ :=
  Multiplicative.ofAdd 1

private noncomputable def coord : B ≃+ P
    where
  toEquiv := QuadraticAlgebra.equivProd _ _
  map_add' _ _ := rfl

private noncomputable def test (i : Fin 3) : P →+ ZMod 2 :=
  if i = 0 then π.toAddMonoidHom.comp (AddMonoidHom.fst _ _)
  else
    if i = 1 then π.toAddMonoidHom.comp (AddMonoidHom.snd _ _)
    else
      π.toAddMonoidHom.comp (AddMonoidHom.fst _ _) -
        π.toAddMonoidHom.comp (AddMonoidHom.snd _ _)

private lemma testVal (i : Fin 3) (v : P) :
    test i v = if i = 0 then π v.1 else if i = 1 then π v.2 else π v.1 - π v.2 := by
  fin_cases i <;> rfl

private lemma indexPar (i : Fin 3) : (test i).ker.index = 2 := by
  have sur : Function.Surjective (test i) := by
    intro z; obtain ⟨x, e⟩ := ZMod.ringHom_surjective π z; fin_cases i
    · exact ⟨(x, 0), e⟩
    · exact ⟨(0, x), e⟩
    · exact ⟨(x, 0), by change π x - π 0 = z; rw [map_zero, sub_zero, e]⟩
  rw [AddSubgroup.index_ker, (test i).range_eq_top_of_surjective sur,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]

private lemma allIndex (H : AddSubgroup P) (hh : H.index = 2) :
    ∃ i : Fin 3, H = (test i).ker := by
  classical
  have twice (x : P) : x + x ∈ H := by
    have e := H.nsmul_index_mem x
    rwa [hh, two_nsmul] at e
  have par (x y : P) (a : π x.1 = π y.1) (b : π x.2 = π y.2) : x ∈ H ↔ y ∈ H := by
    obtain ⟨u, hu⟩ := (parZero _).mp (by rw [map_sub, a, sub_self] : π (x.1 - y.1) = 0)
    obtain ⟨v, hv⟩ := (parZero _).mp (by rw [map_sub, b, sub_self] : π (x.2 - y.2) = 0)
    have e : x - y = (u, v) + (u, v) :=
      Prod.ext (by change x.1 - y.1 = u + u; simpa only [two_mul] using hu)
        (by change x.2 - y.2 = v + v; simpa only [two_mul] using hv)
    have h : x - y ∈ H := e ▸ twice _
    exact
      ⟨fun hx => sub_sub_cancel x y ▸ H.sub_mem hx h, fun hy =>
        sub_add_cancel x y ▸ H.add_mem h hy⟩
  let a : P := (1, 0); let b : P := (0, 1); let c : P := (1, 1)
  have ab : a + b = c := by ext <;> simp [a, b, c]
  have reduce (x : P) :
    x ∈ H ↔
      (if π x.1 = 0 then (if π x.2 = 0 then True else b ∈ H)
      else if π x.2 = 0 then a ∈ H else c ∈ H) := by
    have bit (y : ZMod 2) (h : y ≠ 0) : y = 1 :=
      (show ∀ y : ZMod 2, y ≠ 0 → y = 1 by decide) y h
    split_ifs with u v v
    · exact
        ⟨fun _ => trivial, fun _ =>
          (par x 0 (by simpa using u) (by simpa using v)).mpr H.zero_mem⟩
    · exact par x b (u.trans (map_zero _).symm) ((bit _ v).trans (map_one _).symm)
    · exact par x a ((bit _ u).trans (map_one _).symm) (v.trans (map_zero _).symm)
    · exact par x c ((bit _ u).trans (map_one _).symm) ((bit _ v).trans (map_one _).symm)
  have nt : H ≠ ⊤ := by rintro rfl; simp at hh
  have notBoth : ¬(a ∈ H ∧ b ∈ H) := by
    rintro ⟨ha, hb⟩; apply nt; apply top_unique
    intro x _; rw [reduce]; simp [ha, hb, show c ∈ H from ab ▸ H.add_mem ha hb]
  have someLine : a ∈ H ∨ b ∈ H ∨ c ∈ H := by
    by_contra! miss; have e := AddSubgroup.index_eq_two_iff.mp hh; obtain ⟨v, hv⟩ := e
    have av : a + v ∈ H := (xor_iff_iff_not.mp (hv a)).mpr miss.1
    have bv : b + v ∈ H := (xor_iff_iff_not.mp (hv b)).mpr miss.2.1
    have d : c + (v + v) ∈ H := by rw [← ab, add_add_add_comm a b]; exact H.add_mem av bv
    exact miss.2.2 ((add_sub_cancel_right c _) ▸ H.sub_mem d (twice v))
  have extH (i : Fin 3) (ok : ∀ x : P, test i x = 0 → x ∈ H) : H = (test i).ker := by
    have le : (test i).ker ≤ H := fun x h => ok x h; apply le_antisymm _ le
    apply AddSubgroup.relIndex_eq_one.mp; have eq := AddSubgroup.relIndex_mul_index le
    rw [hh, indexPar] at eq; omega
  rcases someLine with ha | hb | hc
  · exact ⟨1, extH 1 (fun x h => by change π x.2 = 0 at h; rw [reduce]; simp [h, ha])⟩
  · exact ⟨0, extH 0 (fun x h => by change π x.1 = 0 at h; rw [reduce]; simp [h, hb])⟩
  · exact
      ⟨2,
        extH 2
          (fun x h => by
            change π x.1 - π x.2 = 0 at h; rw [reduce, sub_eq_zero.mp h]
            split_ifs; trivial)⟩

private noncomputable def send (i : Fin 3) : P →+ P
    where
  toFun
    v :=
    if i = 0 then (2 * v.1, v.2)
    else if i = 1 then (v.1, 2 * v.2) else (v.1 + v.2, v.1 - v.2)
  map_zero' := by split_ifs <;> simp
  map_add' x y := by split_ifs <;> ext <;> simp <;> ring

private noncomputable def sig (swap : Bool) : P ≃+ P
    where
  toFun v := if swap then (v.2, v.1) else (v.1, -v.2)
  invFun v := if swap then (v.2, v.1) else (v.1, -v.2)
  left_inv x := by cases swap <;> simp
  right_inv x := by cases swap <;> simp
  map_add' x y := by cases swap <;> ext <;> simp [add_comm]

private lemma sendInfo (i : Fin 3) :
    Function.Injective (send i) ∧
      (send i).range = (test i).ker ∧
        ∀ x, send i (sig (decide (i = 2)) x) = sig false (send i x) := by
  have reg {x y : A} (h : 2 * x = 2 * y) : x = y :=
    mul_left_cancel₀ (by norm_num : (2 : A) ≠ 0) h
  constructor
  · intro x y e; have h := congrArg Prod.fst e; have k := congrArg Prod.snd e
    fin_cases i <;>
      simp only [send, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_right_inj' (by norm_num : (2 : A) ≠ 0)] at h k <;>
      apply Prod.ext <;>
      first
      | assumption
      | apply reg; linear_combination h + k
      | apply reg; linear_combination h - k
  refine ⟨?_, ?_⟩
  · ext ⟨a, b⟩; change (∃ x : P, send i x = (a, b)) ↔ test i (a, b) = 0; rw [testVal]
    fin_cases i <;>
      simp only [Fin.isValue, Fin.reduceFinMk, ite_true, ite_false, Fin.zero_ne_one,
        Fin.reduceEq, sub_eq_zero]
    · rw [parZero]
      exact
        ⟨fun ⟨x, h⟩ => ⟨x.1, (congrArg Prod.fst h).symm⟩, fun ⟨x, h⟩ =>
          ⟨(x, b), Prod.ext h.symm rfl⟩⟩
    · rw [parZero]
      exact
        ⟨fun ⟨x, h⟩ => ⟨x.2, (congrArg Prod.snd h).symm⟩, fun ⟨x, h⟩ =>
          ⟨(a, x), Prod.ext rfl h.symm⟩⟩
    · constructor
      · rintro ⟨⟨x, y⟩, h⟩; have u := congrArg Prod.fst h; have v := congrArg Prod.snd h
        change x + y = a at u; change x - y = b at v; rw [← u, ← v, map_add, map_sub]
        exact (show ∀ x y : ZMod 2, x + y = x - y by decide) _ _
      · intro h; obtain ⟨w, hw⟩ := (parZero (a - b)).mp (by rw [map_sub, h, sub_self])
        refine ⟨(a - w, w), Prod.ext ?_ ?_⟩
        · change a - w + w = a; ring
        · change a - w - w = b; linear_combination hw
  · intro x; fin_cases i <;> ext <;> simp [send, sig]; ring

open CategoryTheory Rep Rep.FiniteCyclicGroup

private lemma generated : ∀ x : C₂, x ∈ Subgroup.zpowers t := by
  intro x; rcases (show ∀ z : C₂, z = 1 ∨ z = t by decide +kernel) x with rfl | rfl
  · exact (Subgroup.zpowers t).one_mem
  · exact Subgroup.mem_zpowers t

private noncomputable abbrev repm {X : Type} [AddCommGroup X] (E : X ≃+ P) (s : Bool) :
    Rep ℤ C₂ :=
  Rep.of
    (show Representation ℤ C₂ X from
      {
        toFun := fun g =>
          if g = 1 then LinearMap.id
          else ((E.trans (sig s)).trans E.symm).toIntLinearEquiv.toLinearMap,
        map_one' := by rw [ite_eq_left rfl]; rfl,
        map_mul' := by
          intro a b
          rcases (show ∀ z : C₂, z = 1 ∨ z = t by decide +kernel) a with rfl | rfl <;>
                rcases (show ∀ z : C₂, z = 1 ∨ z = t by decide +kernel) b with rfl |
                  rfl <;>
              simp only [one_mul, mul_one, show t ≠ 1 by decide, show t * t = 1 by decide,
                ite_false] <;>
            first
            | rfl
            | ext x; change x = E.symm (sig s (E (E.symm (sig s (E x)))))
              rw [E.apply_symm_apply,
                show sig s (sig s (E x)) = E x from (sig s).left_inv _,
                E.symm_apply_apply] })

private lemma coordSig {X : Type} [AddCommGroup X] (E : X ≃+ P) (s : Bool) (x : X) :
    E ((repm E s).ρ t x) = sig s (E x) := by
  change
    E
        ((if t = 1 then LinearMap.id
          else ((E.trans (sig s)).trans E.symm).toIntLinearEquiv.toLinearMap)
          x) =
      _
  rw [ite_eq_right (by decide : t ≠ 1)]; exact E.apply_symm_apply _

private lemma coordN {X : Type} [AddCommGroup X] (E : X ≃+ P) (s : Bool) (x : X) :
    E ((repm E s).norm.asHom.hom x) = E x + sig s (E x) := by
  let e : Fin 2 ≃ C₂ :=
    { toFun := fun i => Multiplicative.ofAdd (i.val : ZMod 2),
      invFun := fun x => ⟨x.toAdd.val, x.toAdd.val_lt⟩, left_inv := by decide +kernel,
      right_inv := by decide +kernel }
  change E ((∑ g : C₂, (repm E s).ρ g) x) = _
  rw [LinearMap.sum_apply, ← e.sum_comp, Fin.sum_univ_two]
  change E ((repm E s).ρ 1 x + (repm E s).ρ t x) = _; rw [map_add, map_one, coordSig]; rfl

private lemma fiberSize {X Y Z : Type*} (p : X → Y) (q : X → Z)
    (ps : Function.Surjective p) (qs : Function.Surjective q)
    (eq : ∀ a b, p a = p b ↔ q a = q b) : Nat.card Y = Nat.card Z := by
  classical choose l hl using ps; choose r hr using qs
  let e : Y ≃ Z :=
    { toFun := fun x => q (l x), invFun := fun z => p (r z),
      left_inv := fun x => ((eq _ _).mpr (hr _)).trans (hl x),
      right_inv := fun z => ((eq _ _).mp (hl _)).trans (hr z) }
  exact Nat.card_congr e

private lemma modelSize {X : Type} [AddCommGroup X] (E : X ≃+ P) (s : Bool) (n : ℕ)
    (hn : 0 < n) : Nat.card (groupCohomology (repm E s) n) = if s then 1 else 2 := by
  classical
  let R := repm E s; let g := t; let D := (applyAsHom R g - 𝟙 R).hom.toLinearMap
  let N := R.norm.asHom.hom.toLinearMap
  have d (x : X) : E (D x) = sig s (E x) - E x := by
    change E ((R.ρ t x : X) - (x : X)) = _; rw [map_sub, coordSig]
  have norm (x : X) : E (N x) = E x + sig s (E x) := coordN ..
  let _deepUnitsNonzeroDegree : NeZero n := ⟨hn.ne'⟩
  have z2 {a : A} (z : a + a = 0) : a = 0 :=
    (mul_eq_zero.mp ((two_mul a).trans z)).resolve_left (by norm_num)
  rcases Nat.even_or_odd n with he | ho
  · let p := groupCohomologyπEven R g generated n he
    have ps : Function.Surjective p := (ModuleCat.epi_iff_surjective _).mp inferInstance
    have eq (x y : D.ker) : p x = p y ↔ ∃ u : X, N u = x.val - y.val :=
      groupCohomologyπEven_eq_iff ..
    have fixed (x : D.ker) : sig s (E x.val) = E x.val :=
      sub_eq_zero.mp ((d _).symm.trans ((congrArg E x.property).trans E.map_zero))
    cases s with
    |
      true =>
      suffices h : ∀ x : groupCohomology R n, x = 0 by
        let _deepUnitsEvenTrivial : Unique (groupCohomology R n) := ⟨⟨0⟩, h⟩
        exact Nat.card_unique
      intro z; obtain ⟨x, rfl⟩ := ps z; rw [show 0 = p 0 from p.hom.map_zero.symm, eq]
      let a := (E x.val).1; refine ⟨E.symm (a, 0), E.injective ?_⟩
      rw [norm, E.apply_symm_apply, map_sub]; have h := congrArg Prod.fst (fixed x)
      change (E x.val).2 = (E x.val).1 at h; change (a, 0) + (0, a) = E x.val - E 0
      rw [E.map_zero, sub_zero]; exact Prod.ext (add_zero _) ((zero_add _).trans h.symm)
    |
      false =>
      have shape (x : D.ker) : (E x.val).2 = 0 :=
        z2
          (by
            have h := congrArg Prod.snd (fixed x)
            change -(E x.val).2 = (E x.val).2 at h; linear_combination -h)
      let q (x : D.ker) := π (E x.val).1
      have sur : Function.Surjective q := by
        intro z
        obtain ⟨a, ha⟩ := ZMod.ringHom_surjective π z; let x := E.symm (a, 0)
        have ex : E x = (a, 0) := E.apply_symm_apply _
        exact
          ⟨⟨x, E.injective (by rw [d, ex, E.map_zero]; ext <;> simp [sig])⟩, by
            change π (E x).1 = z; rw [ex]; exact ha⟩
      refine (fiberSize p q ps sur (fun x y => ?_)).trans (Nat.card_zmod 2); rw [eq]
      change _ ↔ π (E x.val).1 = π (E y.val).1; rw [← sub_eq_zero, ← map_sub, parZero]
      constructor
      · rintro ⟨u, h⟩; have k := congrArg (fun z : X => (E z).1) h
        simp only [norm, map_sub, Prod.fst_sub] at k
        exact ⟨(E u).1, by change (E u).1 + (E u).1 = _ at k; rw [two_mul, k]⟩
      · rintro ⟨a, ha⟩; refine ⟨E.symm (a, 0), E.injective ?_⟩
        rw [norm, E.apply_symm_apply, E.map_sub]; apply Prod.ext
        · change a + a = _; rw [← two_mul]; exact ha.symm
        · change 0 + -0 = (E x.val).2 - (E y.val).2; rw [shape, shape]; ring
  · let p := groupCohomologyπOdd R g generated n ho
    have ps : Function.Surjective p := (ModuleCat.epi_iff_surjective _).mp inferInstance
    have eq (x y : N.ker) : p x = p y ↔ ∃ u : X, D u = x.val - y.val :=
      groupCohomologyπOdd_eq_iff ..
    have anti (x : N.ker) : E x.val + sig s (E x.val) = 0 :=
      (norm _).symm.trans ((congrArg E x.property).trans E.map_zero)
    cases s with
    |
      true =>
      suffices h : ∀ x : groupCohomology R n, x = 0 by
        let _deepUnitsOddTrivial : Unique (groupCohomology R n) := ⟨⟨0⟩, h⟩
        exact Nat.card_unique
      intro z; obtain ⟨x, rfl⟩ := ps z; rw [show 0 = p 0 from p.hom.map_zero.symm, eq]
      let a := (E x.val).1; refine ⟨E.symm (0, a), E.injective ?_⟩
      rw [d, E.apply_symm_apply, map_sub]; have h := congrArg Prod.fst (anti x)
      change (E x.val).1 + (E x.val).2 = 0 at h; change (a, 0) - (0, a) = E x.val - E 0
      rw [E.map_zero, sub_zero]
      exact
        Prod.ext (sub_zero _)
          (by
            change 0 - a = _; rw [zero_sub]; change -(E x.val).1 = (E x.val).2
            linear_combination -h)
    |
      false =>
      have shape (x : N.ker) : (E x.val).1 = 0 := z2 (congrArg Prod.fst (anti x))
      let q (x : N.ker) := π (E x.val).2
      have sur : Function.Surjective q := by
        intro z
        obtain ⟨a, ha⟩ := ZMod.ringHom_surjective π z; let x := E.symm (0, a)
        have ex : E x = (0, a) := E.apply_symm_apply _
        exact
          ⟨⟨x, E.injective (by rw [norm, ex, E.map_zero]; ext <;> simp [sig])⟩, by
            change π (E x).2 = z; rw [ex]; exact ha⟩
      refine (fiberSize p q ps sur (fun x y => ?_)).trans (Nat.card_zmod 2); rw [eq]
      change _ ↔ π (E x.val).2 = π (E y.val).2; rw [← sub_eq_zero, ← map_sub, parZero]
      constructor
      · rintro ⟨u, h⟩; have k := congrArg (fun z : X => (E z).2) h
        simp only [d, map_sub, Prod.snd_sub] at k
        exact ⟨-(E u).2, by change -(E u).2 - (E u).2 = _ at k; linear_combination -k⟩
      · rintro ⟨a, ha⟩; refine ⟨E.symm (0, -a), E.injective ?_⟩
        rw [d, E.apply_symm_apply, E.map_sub]; apply Prod.ext
        · change 0 - 0 = (E x.val).1 - (E y.val).1; rw [shape, shape]
        · change -(-a) - (-a) = (E x.val).2 - (E y.val).2; linear_combination -ha

private lemma models {X : Type} [AddCommGroup X] (L : X ≃+ P) :
    let H (i : Fin 3) := (test i).ker.comap L.toAddMonoidHom
    (∀ i, (H i).index = 2) ∧
      Function.Injective H ∧
        (∀ N : AddSubgroup X, N.index = 2 → ∃ i, N = H i) ∧
          ∀ i, ∃ S : P ≃+ H i, ∀ v, L (S v).val = send i v := by
  intro H
  have e (i : Fin 3) (v : P) : L.symm v ∈ H i ↔ test i v = 0 := by
    change test i (L (L.symm v)) = 0 ↔ _; rw [L.apply_symm_apply]
  have bits :
    ∀ i j : Fin 3,
      i ≠ j →
        ∃ a b : ZMod 2,
          (if i = 0 then a else if i = 1 then b else a - b) = 0 ∧
            (if j = 0 then a else if j = 1 then b else a - b) ≠ 0 :=
    by decide +kernel
  refine
    ⟨fun i => ((test i).ker.index_comap_of_surjective L.surjective).trans (indexPar i),
      ?_, ?_, ?_⟩
  · intro i j same; by_contra ne; obtain ⟨a, b, u, v⟩ := bits i j ne
    obtain ⟨x, hx⟩ := ZMod.ringHom_surjective π a
    obtain ⟨y, hy⟩ := ZMod.ringHom_surjective π b
    have hi : L.symm (x, y) ∈ H i :=
      (e ..).mpr (by rw [testVal]; simpa only [hx, hy] using u)
    rw [same] at hi; have h := (e ..).mp hi; rw [testVal] at h
    change (if j = 0 then π x else if j = 1 then π y else π x - π y) = 0 at h
    exact v (by rwa [hx, hy] at h)
  · intro N n
    obtain ⟨i, hi⟩ := allIndex (N.map L.toAddMonoidHom) ((N.index_map_equiv L).trans n)
    exact
      ⟨i, by
        dsimp only [H]
        rw [← hi, AddSubgroup.comap_map_eq_self_of_injective L.injective]⟩
  · intro i
    let f :=
      (L.symm.toAddMonoidHom.comp (send i)).codRestrict (H i)
        (fun v =>
          (e ..).mpr (show send i v ∈ (test i).ker from (sendInfo i).2.1 ▸ ⟨v, rfl⟩))
    have b : Function.Bijective f := by
      constructor
      · intro x y h; exact (sendInfo i).1 (L.symm.injective (congrArg Subtype.val h))
      · intro y; have m : L y.val ∈ (test i).ker := y.property
        rw [← (sendInfo i).2.1] at m; obtain ⟨v, h⟩ := m
        exact ⟨v, Subtype.ext (L.symm_apply_eq.mpr h)⟩
    exact ⟨AddEquiv.ofBijective f b, fun v => L.apply_symm_apply _⟩

private lemma coordStar (x : B) : coord (star x) = sig false (coord x) :=
  Prod.ext (by change (star x).re = x.re; simp) rfl

private lemma logParity (r : ℕ) (hr : 2 ≤ r) (x : B) :
    π (logC r hr x).re = π x.re ∧ π (logC r hr x).im = π x.im := by
  obtain ⟨v, h⟩ := symR (logSpec r hr x 0)
  change logC r hr x - x = (2 : B) ^ (0 + 1) * v at h; rw [twoScale, pow_one] at h
  exact
    ⟨sub_eq_zero.mp
        (by rw [← map_sub, parZero]; exact ⟨v.re, congrArg QuadraticAlgebra.re h⟩),
      sub_eq_zero.mp
        (by rw [← map_sub, parZero]; exact ⟨v.im, congrArg QuadraticAlgebra.im h⟩)⟩

/-- **The unique acyclic index-two subgroup of deep dyadic quadratic units.**
Fix a square root of two and write the integer ring in the basis one and that root.
In $U_r=1+2^r\mathbb Z_2[\sqrt2]$, $r\ge2$, there are exactly three subgroups of index
two. Exactly one has vanishing cohomology in every positive degree under conjugation:
it consists of the $1+2^r(a+b\sqrt2)$ with $a\equiv b\pmod 2$.
Its logarithm has basis $2^r(1+\sqrt2)$ and $2^r(1-\sqrt2)$; conjugation exchanges them. On each of
the other two logarithm lattices it fixes one basis vector and negates the other. The full unit
group at this depth and the two split lattices have cohomology of order two in every positive
degree. The normalized logarithm is specified by congruences for successive powers of the unit,
without choosing signs.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter III, constructions in the proofs of Lemmas 2.3–2.4, p. 104. The example, the
classification of the three subgroups for every $r\ge 2$, and the minimum index of an acyclic
subgroup at each such depth are derived here. -/
public theorem dyadic_quadratic_minimal_acyclic_unit_subgroup (r : ℕ) (hr : 2 ≤ r) :
    let _deepUnitRationalPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
    let B := QuadraticAlgebra ℤ_[2] 2 0
    let P := ℤ_[2] × ℤ_[2]
    let C := Multiplicative (ZMod 2)
    let σ : C := Multiplicative.ofAdd 1
    let π : ℤ_[2] →+* ZMod 2 := PadicInt.toZMod
    ∃ U : Subgroup Bˣ,
      (∀ u : Bˣ, u ∈ U ↔ (2 : B) ^ r ∣ u.val - 1) ∧
        ∃ (L : Additive U ≃+ P) (H : Fin 3 → AddSubgroup (Additive U)) (ρ :
          Representation ℤ C (Additive U)),
          (∀ u : U,
              ∀ k : ℕ,
                ∃ y : B,
                  u.val.val ^ (2 ^ k) = 1 + 2 ^ (r + k) * y ∧
                    (2 : B) ^ (k + 1) ∣
                      y - (⟨(L (Additive.ofMul u)).1, (L (Additive.ofMul u)).2⟩ : B)) ∧
            (∀ u : U, ((ρ σ (Additive.ofMul u)).toMul.val.val) = star u.val.val) ∧
              (∀ n : ℕ, 0 < n → Nat.card (groupCohomology (Rep.of ρ) n) = 2) ∧
                (∀ i, (H i).index = 2) ∧
                  Function.Injective H ∧
                    (∀ N : AddSubgroup (Additive U), N.index = 2 → ∃ i, N = H i) ∧
                      ∀ i,
                        (∀ (u : U) (x : B),
                            u.val.val = 1 + 2 ^ r * x →
                              (Additive.ofMul u ∈ H i ↔
                                if i = 0 then π x.re = 0
                                else if i = 1 then π x.im = 0 else π x.re = π x.im)) ∧
                          ∃ (S : P ≃+ H i) (τ : Representation ℤ C (H i)),
                            (∀ v : P,
                                L (S v).val =
                                  if i = 0 then (2 * v.1, v.2)
                                  else
                                    if i = 1 then (v.1, 2 * v.2)
                                    else (v.1 + v.2, v.1 - v.2)) ∧
                              (∀ u : H i, (τ σ u).val = ρ σ u.val) ∧
                                ∀ n : ℕ,
                                  0 < n →
                                    Nat.card (groupCohomology (Rep.of τ) n) =
                                      if i = 2 then 1 else 2 := by
  intro _deepUnitRationalPrime B₀ P₀ C σ p; obtain ⟨E, logval, loglim⟩ := logIso r hr
  let L := E.trans coord; let H (i : Fin 3) := (test i).ker.comap L.toAddMonoidHom
  obtain ⟨ix, inj, all, sub⟩ := models L; let R := repm L false
  refine
    ⟨deep r, fun _ => Iff.rfl, L, H, R.ρ, ?_, ?_, fun n hn => modelSize L false n hn, ix,
      inj, all, ?_⟩
  · intro u k; obtain ⟨y, h, c⟩ := loglim u k; exact ⟨y, h, c⟩
  · intro u; obtain ⟨x, hx⟩ := u.property
    have uval : u.val.val = 1 + 2 ^ r * x := by linear_combination hx
    obtain ⟨f, hf, _⟩ := chart r hr; let v := f (star x)
    have lv : L (Additive.ofMul v) = sig false (L (Additive.ofMul u)) := by
      change coord (E (Additive.ofMul v)) = sig false (coord (E (Additive.ofMul u)))
      rw [logval v (star x) (hf _), logval u x uval, conjugateLog, coordStar]
    have same : R.ρ σ (Additive.ofMul u) = Additive.ofMul v :=
      L.injective ((coordSig L false _).trans lv.symm)
    calc
      ((R.ρ σ (Additive.ofMul u)).toMul.val.val) = v.val.val :=
        congrArg (fun a : Additive (deep r) => a.toMul.val.val) same
      _ = star u.val.val := by
        change (f (star x)).val.val = star u.val.val
        rw [hf, uval]; simp [star_mul']
  · intro i; refine ⟨?_, ?_⟩
    · intro u x eq; change (test i (coord (E (Additive.ofMul u))) = 0) ↔ _
      rw [logval u x eq, testVal]
      change
        (if i = 0 then π (logC r hr x).re
            else
              if i = 1 then π (logC r hr x).im
              else π (logC r hr x).re - π (logC r hr x).im) =
            0 ↔
          _
      rw [(logParity r hr x).1, (logParity r hr x).2]
      split_ifs <;>
        first
        | rfl
        | exact sub_eq_zero
    · obtain ⟨S, hS⟩ := sub i; let s := decide (i = 2); let V := repm S.symm s
      refine ⟨S, V.ρ, fun v => hS v, ?_, ?_⟩
      · intro u; apply L.injective
        have eq (a : H i) : L a.val = send i (S.symm a) := by
          rw [← hS, S.apply_symm_apply]
        calc
          L (V.ρ σ u).val = send i (S.symm (V.ρ σ u)) := eq _
          _ = send i (sig s (S.symm u)) := (congrArg (send i) (coordSig S.symm s u))
          _ = sig false (L u.val) :=
            (((sendInfo i).2.2 _).trans (congrArg (sig false) (eq u).symm))
          _ = _ := (coordSig L false u.val).symm
      · intro n hn; simpa only [s, decide_eq_true_eq] using modelSize S.symm s n hn


end PadicInt
