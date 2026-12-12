/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic

/-!
# The unit extension of a p-adic multiplicative period quotient

## References

* J. S. Milne, *Elliptic Curves*, second edition, Chapter III, the Tate-curve subsection.
-/
namespace Padic
open Filter Multiplicative
open scoped Topology
variable (p : ℕ) [hp : Fact p.Prime]
private noncomputable def piU : ℚ_[p]ˣ :=
  Units.mk0 p (Nat.cast_ne_zero.mpr hp.out.ne_zero)

private noncomputable def iU : ℤ_[p]ˣ →* ℚ_[p]ˣ :=
  Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom

private noncomputable def valU : ℚ_[p]ˣ →* Multiplicative ℤ
    where
  toFun x := ofAdd x.val.valuation
  map_one' := Padic.valuation_one
  map_mul' x y := Padic.valuation_mul x.ne_zero y.ne_zero

private lemma valPi : (valU p (piU p)).toAdd = 1 :=
  Padic.valuation_p

private lemma vu (u : ℤ_[p]ˣ) : (valU p (iU p u)).toAdd = 0 := by
  have ne : (((iU p u).val : ℚ_[p])) ≠ 0 := Units.ne_zero _
  have one : ‖(iU p u).val‖ = 1 := PadicInt.norm_units u
  have norm := Padic.norm_eq_zpow_neg_valuation ne; rw [one] at norm
  exact
    neg_eq_zero.mp
      ((zpow_right_injective₀ (show (0 : ℝ) < p by exact_mod_cast hp.out.pos)
          (show (p : ℝ) ≠ 1 by exact_mod_cast hp.out.ne_one))
        (by simpa using norm.symm :
          (p : ℝ) ^ (-(iU p u).val.valuation) = (p : ℝ) ^ (0 : ℤ)))

private lemma valCont : Continuous (valU p) := by
  rw [continuous_iff_continuousAt]; intro x
  apply (continuousAt_const (y := valU p x)).congr_of_eventuallyEq
  have ev : ∀ᶠ y : ℚ_[p]ˣ in 𝓝 x, ‖y.val - x.val‖ < ‖x.val‖ := by
    apply
      (isOpen_lt (Units.continuous_val.sub continuous_const).norm
          continuous_const).mem_nhds
    simp
  filter_upwards [ev] with y hy
  apply toAdd.injective; change y.val.valuation = x.val.valuation
  have n : ‖y.val‖ = ‖x.val‖ := by
    simpa using
      Padic.norm_eq_of_norm_add_lt_right (z1 := y.val) (z2 := -x.val)
        (by simpa [sub_eq_add_neg] using hy)
  rw [Padic.norm_eq_zpow_neg_valuation y.ne_zero,
    Padic.norm_eq_zpow_neg_valuation x.ne_zero] at n
  exact
    neg_injective
      ((zpow_right_injective₀ (show (0 : ℝ) < p by exact_mod_cast hp.out.pos)
          (show (p : ℝ) ≠ 1 by exact_mod_cast hp.out.ne_one))
        n)

private lemma valZero {x : ℚ_[p]ˣ} (h : (valU p x).toAdd = 0) :
    ∃ u : ℤ_[p]ˣ, iU p u = x := by
  change x.val.valuation = 0 at h
  let u :=
    PadicInt.mkUnits (u := x.val)
      (by rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, h]; simp)
  exact ⟨u, Units.ext rfl⟩

private lemma iInj : Function.Injective (iU p) := fun _ _ e =>
  Units.ext (Subtype.ext (congrArg Units.val e))

private lemma iCont : Continuous (iU p) := by
  have cc : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val
  apply Units.continuous_iff.mpr; constructor
  · exact cc.comp Units.continuous_val
  · change Continuous fun x : ℤ_[p]ˣ => (((x⁻¹).val : ℤ_[p]) : ℚ_[p])
    exact cc.comp (Units.continuous_val.comp continuous_inv)

private lemma noAdd (A : AddSubgroup ℚ_[p]) [DiscreteTopology A] : A = ⊥ := by
  apply le_antisymm _ bot_le; intro a ha; by_contra hn
  have na : a ≠ 0 := hn
  let s (n : ℕ) : A := ⟨(p ^ n) • a, A.nsmul_mem ha _⟩
  have ht : Tendsto s atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n : ℕ => (p ^ n) • a) atTop (𝓝 (0 : ℚ_[p]))
    simpa [nsmul_eq_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
            (Padic.norm_p_lt_one (p := p))).mul_const
        a
  have ev : ∀ᶠ n in atTop, s n = 0 :=
    ht (isOpen_discrete ({0} : Set A) |>.mem_nhds (Set.mem_singleton _))
  obtain ⟨n, e⟩ := ev.exists; have z := congrArg Subtype.val e
  change (p ^ n) • a = 0 at z; simp [nsmul_eq_mul, na, hp.out.ne_zero] at z

private lemma zmodHom {G : Type*} [CommGroup G] (d : ℕ) (x : G) (h : x ^ d = 1) :
    ∃ s : Multiplicative (ZMod d) →* G, ∀ n : ℤ, s (ofAdd (n : ZMod d)) = x ^ n := by
  let z : ℤ →+ Additive G := zmultiplesHom (Additive G) (Additive.ofMul x)
  have e : z d = 0 := by change Additive.ofMul (x ^ (d : ℤ)) = 0; simp [h]
  let f := ZMod.lift d ⟨z, e⟩
  exact
    ⟨AddMonoidHom.toMultiplicativeLeft f, fun n =>
      congrArg Additive.toMul (ZMod.lift_coe d ⟨z, e⟩ n)⟩

private lemma exactData (d : ℕ) (hd : 0 < d) (u : ℤ_[p]ˣ) :
    let q := (piU p) ^ d * iU p u
    let T := ℚ_[p]ˣ ⧸ Subgroup.zpowers q
    let pr := QuotientGroup.mk' (Subgroup.zpowers q)
    DiscreteTopology (Subgroup.zpowers q) ∧
      IsClosed (Subgroup.zpowers q : Set ℚ_[p]ˣ) ∧
        CompactSpace T ∧
          ∃ v : T →* Multiplicative (ZMod d),
            Continuous v ∧
              Function.Surjective v ∧
                (∀ x, (v (pr x)).toAdd = ((valU p x).toAdd : ℤ)) ∧
                  Function.Injective (pr.comp (iU p)) ∧
                    v.ker = (pr.comp (iU p)).range ∧
                      ((∃ s : Multiplicative (ZMod d) →* T, v.comp s = MonoidHom.id _) ↔
                        ∃ w : ℤ_[p]ˣ, w ^ d = u) := by
  classical
  intro q T pr; let nz : NeZero d := ⟨hd.ne'⟩
  have vq : (valU p q).toAdd = d := by
    simp [q, map_mul, map_pow, toAdd_mul, toAdd_pow, valPi, vu]
  have discrete : DiscreteTopology (Subgroup.zpowers q) := by
    apply
      DiscreteTopology.of_continuous_injective ((valCont p).comp continuous_subtype_val)
    rintro ⟨x, m, hx⟩ ⟨y, n, hy⟩ eq; subst x y
    have H := congrArg toAdd eq
    change (valU p (q ^ m)).toAdd = (valU p (q ^ n)).toAdd at H
    simp only [map_zpow, toAdd_zpow, vq, zsmul_eq_mul] at H
    exact
      Subtype.ext
        (congrArg (q ^ ·) (mul_right_cancel₀ (Int.natCast_ne_zero.mpr hd.ne') H))
  let inst := discrete
  let f := ((Int.castAddHom (ZMod d)).toMultiplicative).comp (valU p)
  let v : T →* Multiplicative (ZMod d) :=
    QuotientGroup.lift _ f
      (by
        rintro x ⟨m, rfl⟩; rw [MonoidHom.mem_ker, map_zpow]
        change ((ofAdd (((valU p q).toAdd : ℤ) : ZMod d)) : _) ^ m = 1; rw [vq]; simp)
  have vp (x) : (v (pr x)).toAdd = ((valU p x).toAdd : ℤ) := rfl
  have cont : Continuous v := by
    rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    exact
      (continuous_of_discreteTopology (f :=
            ((Int.castAddHom (ZMod d)).toMultiplicative))).comp
        (valCont p)
  have piLift (n : ℤ) : (v (pr ((piU p) ^ n))).toAdd = (n : ZMod d) := by
    rw [vp, map_zpow, toAdd_zpow, valPi]; simp
  have onto : Function.Surjective v := fun t =>
    ⟨pr ((piU p) ^ (t.toAdd.val : ℤ)), toAdd.injective (by rw [piLift]; simp)⟩
  have inj : Function.Injective (pr.comp (iU p)) :=
    (injective_iff_map_eq_one _).mpr
      (by
        intro w ew; obtain ⟨m, em⟩ := (QuotientGroup.eq_one_iff _).mp ew
        have H := congrArg (fun x => (valU p x).toAdd) em
        have hm : m = 0 := by simpa [vu, map_zpow, toAdd_zpow, vq, hd.ne'] using H
        subst m
        exact iInj p (by simpa using em.symm))
  have ker : v.ker = (pr.comp (iU p)).range := by
    ext t; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ t; constructor
    · intro h
      have H : (((valU p x).toAdd : ℤ) : ZMod d) = 0 :=
        congrArg toAdd (show v (pr x) = 1 from h)
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp H
      obtain ⟨w, ew⟩ :=
        valZero p (x := x / q ^ m)
          (by simp [map_div, toAdd_div, map_zpow, toAdd_zpow, vq, hm]; ring)
      refine ⟨w, ?_⟩; change pr (iU p w) = pr x
      rw [ew, map_div, map_zpow,
        show pr q = 1 from (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers q)]
      simp
    · rintro ⟨w, ew⟩; rw [← ew]; apply toAdd.injective
      change (((valU p (iU p w)).toAdd : ℤ) : ZMod d) = 0; rw [vu]; simp
  let rep : ℤ_[p]ˣ × Fin d → T := fun z => pr (iU p z.1 * (piU p) ^ z.2.val)
  have rc : Continuous rep :=
    QuotientGroup.continuous_mk.comp
      (((iCont p).comp continuous_fst).mul
        ((continuous_of_discreteTopology (f := fun j : Fin d => (piU p) ^ j.val)).comp
          continuous_snd))
  have ontoRep : Function.Surjective rep := by
    intro t; let a := (v t).toAdd; let j : Fin d := ⟨a.val, a.val_lt⟩
    have vv : v (pr ((piU p) ^ j.val)) = v t :=
      toAdd.injective (by simpa [j, a] using piLift (j.val : ℤ))
    have mem : t / pr ((piU p) ^ j.val) ∈ v.ker := by
      rw [MonoidHom.mem_ker, map_div, vv, div_self']
    obtain ⟨w, ew⟩ := ker ▸ mem; refine ⟨(w, j), ?_⟩; change pr (_ * _) = t; rw [map_mul]
    exact
      eq_mul_inv_iff_mul_eq.mp
        (by simpa only [div_eq_mul_inv, MonoidHom.comp_apply] using ew)
  let compact : CompactSpace T := ⟨ontoRep.range_eq ▸ isCompact_range rc⟩
  refine
    ⟨discrete, Subgroup.isClosed_of_discreteTopology, compact, v, cont, onto, vp, inj,
      ker, ?_⟩
  constructor
  · rintro ⟨s, hs⟩; let z := ofAdd (1 : ZMod d)
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective _ (s z)
    have ch : (v (pr x)).toAdd = 1 := by
      rw [hx]
      exact congrArg toAdd (DFunLike.congr_fun hs z)
    rw [vp] at ch
    have dd : (d : ℤ) ∣ (valU p x).toAdd - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; rw [ch]; simp)
    obtain ⟨m, hm⟩ := dd; let y := x / q ^ m
    have cy : (valU p y).toAdd = 1 := by
      simp [y, map_div, toAdd_div, map_zpow, toAdd_zpow, vq]; nlinarith
    have py : pr y = s z := by
      simp only [y, map_div, map_zpow,
        show pr q = 1 from (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers q),
        one_zpow, div_one]
      exact hx
    have one : pr (y ^ d) = 1 := by
      rw [map_pow, py, ← map_pow]
      change s (ofAdd (d • (1 : ZMod d))) = 1; simp
    obtain ⟨k, ek⟩ := (QuotientGroup.eq_one_iff _).mp one
    have nk := congrArg (fun a => (valU p a).toAdd) ek
    have nk' : k * (d : ℤ) = d := by
      simpa [map_pow, map_zpow, toAdd_pow, toAdd_zpow, cy, vq] using nk
    have k1 : k = 1 := by
      nlinarith [mul_right_cancel₀ (Int.natCast_ne_zero.mpr hd.ne')
          (show k * (d : ℤ) = 1 * d by simpa using nk')]
    change q ^ k = y ^ d at ek; rw [k1, zpow_one] at ek
    obtain ⟨w, ew⟩ :=
      valZero p (x := y / piU p) (by rw [map_div, toAdd_div, cy, valPi]; simp)
    refine ⟨w, iInj p ?_⟩; rw [map_pow, ew, div_pow, ← ek]; simp [q]
  · rintro ⟨w, ew⟩; let g := pr (piU p * iU p w)
    have gg : g ^ d = 1 := by
      change (pr _) ^ d = 1
      rw [← map_pow, mul_pow, ← map_pow, ew]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers q)
    obtain ⟨s, hs⟩ := zmodHom d g gg
    refine ⟨s, ?_⟩; apply MonoidHom.ext; intro x
    obtain ⟨n, en⟩ := ZMod.intCast_surjective x.toAdd; change v (s x) = x
    rw [show x = ofAdd (n : ZMod d) from toAdd.injective en.symm, hs, map_zpow]
    apply toAdd.injective
    simp [g, vp, map_mul, toAdd_mul, toAdd_zpow, valPi, vu]

private lemma splitIso {U Z T : Type*} [CommGroup U] [CommGroup Z] [CommGroup T]
    [TopologicalSpace U] [TopologicalSpace Z] [TopologicalSpace T] [ContinuousMul T]
    [CompactSpace U] [CompactSpace Z] [DiscreteTopology Z] [T2Space T] (i : U →* T)
    (v : T →* Z) (hi : Function.Injective i) (hc : Continuous i) (ker : v.ker = i.range)
    (s : Z →* T) (hs : v.comp s = MonoidHom.id _) : Nonempty (T ≃ₜ* (U × Z)) := by
  let f : U × Z →* T := i.coprod s
  have vi (a : U) : v (i a) = 1 := show i a ∈ v.ker from ker.symm ▸ ⟨a, rfl⟩
  have vs (a : Z) : v (s a) = a := DFunLike.congr_fun hs a
  have cs : Continuous s := continuous_of_discreteTopology
  have cf : Continuous f := (hc.comp continuous_fst).mul (cs.comp continuous_snd)
  have inj : Function.Injective f :=
    (injective_iff_map_eq_one f).mpr
      (by
        rintro ⟨a, b⟩ eq; change i a * s b = 1 at eq; have h := congrArg v eq
        rw [map_mul, vi, vs, map_one, one_mul] at h; subst b
        simp only [map_one, mul_one] at eq
        exact Prod.ext (hi (eq.trans i.map_one.symm)) rfl)
  have surj : Function.Surjective f := by
    intro t
    have k : t / s (v t) ∈ v.ker := by rw [MonoidHom.mem_ker, map_div, vs, div_self']
    obtain ⟨a, ha⟩ := ker ▸ k
    exact ⟨(a, v t), by change i a * s (v t) = t; rw [ha, div_mul_cancel]⟩
  let e := MulEquiv.ofBijective f ⟨inj, surj⟩
  let h := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) cf
  let e' : U × Z ≃ₜ* T :=
    { e with
      continuous_toFun := cf
      continuous_invFun := h.continuous_invFun }
  exact ⟨e'.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The p-adic period quotient is a compact extension of a cyclic group by units.**
Let $q=p^du$ with $d>0$ and $u\in\mathbb Z_p^\times$. In $\mathbb Q_p^\times/q^{\mathbb Z}$ the
image of $\mathbb Z_p^\times$ is a compact subgroup, and the quotient by it, given by the valuation
modulo $d$, is cyclic of order $d$. The extension splits exactly when u is a dth power among
integral units. In particular the pure period pᵈ gives a topological direct product. In contrast,
the additive field has no nonzero discrete subgroup.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), Chapter III, pp. 102–103, describes the discrete-period contrast and the multiplicative quotient. The exact sequence, splitting test and topological direct product are derived here; this is not a proof of analytic uniformization.
-/
public theorem padic_tate_period_quotient_unit_extension (d : ℕ) (hd : 0 < d)
    (u : ℤ_[p]ˣ) :
    let P := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    let i := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
    let q := P ^ d * i u
    let T := ℚ_[p]ˣ ⧸ Subgroup.zpowers q
    let pr := QuotientGroup.mk' (Subgroup.zpowers q)
    (∀ A : AddSubgroup ℚ_[p], DiscreteTopology A → A = ⊥) ∧
      (∀ x : ℚ_[p]ˣ, x.val.valuation = (d : ℤ) → ∃! w : ℤ_[p]ˣ, x = P ^ d * i w) ∧
        DiscreteTopology (Subgroup.zpowers q) ∧
          IsClosed (Subgroup.zpowers q : Set ℚ_[p]ˣ) ∧
            CompactSpace T ∧
              ∃ v : T →* Multiplicative (ZMod d),
                Continuous v ∧
                  Function.Surjective v ∧
                    (∀ x : ℚ_[p]ˣ, (v (pr x)).toAdd = (x.val.valuation : ZMod d)) ∧
                      Function.Injective (pr.comp i) ∧
                        v.ker = (pr.comp i).range ∧
                          ((∃ s : Multiplicative (ZMod d) →* T,
                                v.comp s = MonoidHom.id _) ↔
                              ∃ w : ℤ_[p]ˣ, w ^ d = u) ∧
                            (u = 1 →
                              Nonempty (T ≃ₜ* (ℤ_[p]ˣ × Multiplicative (ZMod d)))) := by
  intro P i q T pr; let nz : NeZero d := ⟨hd.ne'⟩
  obtain ⟨di, cl, co, v, cont, ont, mark, inj, ker, split⟩ := exactData p d hd u
  refine ⟨fun A _ => noAdd p A, ?_, di, cl, co, v, cont, ont, mark, inj, ker, split, ?_⟩
  · intro x xd; change (valU p x).toAdd = (d : ℤ) at xd
    obtain ⟨w, ew⟩ :=
      valZero p (x := x / P ^ d)
        (by
          change (valU p (x / (piU p) ^ d)).toAdd = 0
          simp [map_div, toAdd_div, map_pow, toAdd_pow, valPi, xd])
    have eq : x = P ^ d * i w := by
      rw [show i w = x / P ^ d from ew, mul_comm, div_mul_cancel]
    refine ⟨w, eq, fun b e => iInj p (mul_left_cancel (e.symm.trans eq))⟩
  · intro hu; let closed : IsClosed (Subgroup.zpowers q : Set ℚ_[p]ˣ) := cl
    obtain ⟨s, hs⟩ := split.mpr ⟨1, by simp [hu]⟩
    let cld : IsClosed (Subgroup.zpowers (piU p ^ d * iU p u) : Set ℚ_[p]ˣ) := cl
    let cg : CommGroup T := inferInstanceAs (CommGroup (ℚ_[p]ˣ ⧸ Subgroup.zpowers q))
    let cm : ContinuousMul T :=
      inferInstanceAs (ContinuousMul (ℚ_[p]ˣ ⧸ Subgroup.zpowers q))
    let t2 : T2Space T := inferInstanceAs (T2Space (ℚ_[p]ˣ ⧸ Subgroup.zpowers q))
    exact
      splitIso (T := T) (pr.comp i) v inj (QuotientGroup.continuous_mk.comp (iCont p)) ker
        s hs


end Padic
