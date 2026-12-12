/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # The conjugate-pair involution on odd-dimensional complex projective space

A. Hatcher, *Algebraic Topology*, §2.C, Exercise 3, p. 184.
-/

public section

open Function Set Topology Projectivization
open scoped ComplexConjugate LinearAlgebra.Projectivization
noncomputable section
namespace Projectivization.ConjugatePair

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (J : V →ₛₗ[starRingEnd ℂ] V) {r : ℝ}

theorem inj_of_square (hr : r ≠ 0) (sq : ∀ x, J (J x) = (r : ℂ) • x) : Injective J := by
  intro x y he
  have h := congrArg J he
  rw [sq, sq] at h
  exact (smul_right_injective V (show (r : ℂ) ≠ 0 by exact_mod_cast hr)) h

/-- **An antilinear operator of negative scalar square preserves no complex line.** Suppose a
conjugate-linear operator on a complex vector space squares to multiplication by a
negative real number. No nonzero vector is taken to any complex scalar multiple of
itself.

Source: Derived here from the coordinate map posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.C, Exercise 3, p. 184, whose operator squares to minus the identity. -/
theorem not_scalar_of_negative (hr : r < 0) (sq : ∀ x, J (J x) = (r : ℂ) • x)
    (v : V) (hv : v ≠ 0) (c : ℂ) : J v ≠ c • v := by
  intro h
  have e := sq v
  conv_lhs at e => rw [h, J.map_smulₛₗ, h, smul_smul]
  have scal : conj c * c = (r : ℂ) := smul_left_injective ℂ hv e
  rw [Complex.conj_mul'] at scal
  have he : ‖c‖ ^ 2 = r := by exact_mod_cast scal
  linarith [sq_nonneg ‖c‖]

/-- **A projective involution from a conjugate-linear lift.** A continuous conjugate-linear
map whose square is a nonzero real scalar acts by a homeomorphism of the space of complex
lines. Applying it twice gives the identity on lines even if its square on vectors is
not the identity. The topology on lines is the quotient topology from nonzero vectors.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Exercise 3, p. 184, for the coordinate example. The
homeomorphism for an arbitrary continuous lift of nonzero real square is derived here. -/
def action [TopologicalSpace V] (hc : Continuous J) (hr : r ≠ 0)
    (sq : ∀ x, J (J x) = (r : ℂ) • x) : ℙ ℂ V ≃ₜ ℙ ℂ V := by
  let f := Projectivization.map J (inj_of_square J hr sq)
  have inv : Involutive f := by
    intro p; induction p using Projectivization.ind with | h v hv =>
    change Projectivization.map _ _ (Projectivization.map _ _ (mk ℂ v hv)) = _
    rw [map_mk, map_mk, mk_eq_mk_iff']; exact ⟨(r : ℂ), (sq v).symm⟩
  have cf : Continuous f := Projectivization.continuous_map (inj_of_square J hr sq) hc
  exact ⟨⟨f, f, inv, inv⟩, cf, cf⟩

@[simp] theorem action_mk [TopologicalSpace V] (hc : Continuous J) (hr : r ≠ 0)
    (sq : ∀ x, J (J x) = (r : ℂ) • x) (v : V) (hv : v ≠ 0) :
    action J hc hr sq (mk ℂ v hv) =
      mk ℂ (J v) (fun e ↦ hv (inj_of_square J hr sq (e.trans J.map_zero.symm))) := by rfl

theorem action_twice [TopologicalSpace V] (hc : Continuous J) (hr : r ≠ 0)
    (sq : ∀ x, J (J x) = (r : ℂ) • x) (p : ℙ ℂ V) :
    action J hc hr sq (action J hc hr sq p) = p := by exact (action J hc hr sq).left_inv p

/-- **The sign of a real square decides existence of a fixed projective point.**
On a nonzero complex vector space let a continuous conjugate-linear operator square to a
nonzero real scalar $r$. Its induced involution on lines has a fixed point exactly when
$r>0$. No assumption of finite dimension is needed.

Source: This sign criterion is derived here from the negative-square example posed in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Exercise 3, p. 184. -/
theorem fixed_iff_positive [TopologicalSpace V] [Nontrivial V] (hc : Continuous J) (hr : r ≠ 0)
    (sq : ∀ x, J (J x) = (r : ℂ) • x) : (∃ p, action J hc hr sq p = p) ↔ 0 < r := by
  constructor
  · rintro ⟨p, he⟩; by_contra! h
    induction p using Projectivization.ind with | h v hv =>
    rw [action_mk, mk_eq_mk_iff'] at he
    obtain ⟨c, eq⟩ := he; exact not_scalar_of_negative J (lt_of_le_of_ne h hr) sq v hv c eq.symm
  · intro pos; obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let a : ℂ := Real.sqrt r
    have ha : (starRingEnd ℂ) a = a := Complex.conj_ofReal _
    have aa : a * a = (r : ℂ) := by dsimp [a]; norm_cast; exact Real.mul_self_sqrt pos.le
    let u := a • v + J v
    by_cases hu : u = 0
    · refine ⟨mk ℂ v hv, ?_⟩; rw [action_mk, mk_eq_mk_iff']; refine ⟨-a, ?_⟩
      have eq : a • v + J v = 0 := hu
      rw [neg_smul]; exact neg_eq_of_add_eq_zero_left ((add_comm (J v) (a • v)).trans eq)
    · refine ⟨mk ℂ u hu, ?_⟩; rw [action_mk, mk_eq_mk_iff']; refine ⟨a, ?_⟩
      change a • (a • v + J v) = J (a • v + J v)
      rw [smul_add, smul_smul, aa, J.map_add, J.map_smulₛₗ, ha, sq, add_comm]

-- Consecutive zero-based coordinates 2j and 2j+1, indexed by j : Fin k.
abbrev slot {k : ℕ} (j : Fin k) (t : Fin 2) : Fin (k * 2) := finProdFinEquiv (j, t)

@[expose] def operator (k : ℕ) : (Fin (k * 2) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (k * 2) → ℂ) where
  toFun v i := let jt := finProdFinEquiv.symm i
               if jt.2 = 0 then conj (v (slot jt.1 1)) else -conj (v (slot jt.1 0))
  map_add' x y := by ext i; dsimp; split_ifs <;> simp [add_comm]
  map_smul' c x := by ext i; dsimp; split_ifs <;> simp [mul_neg]

private lemma operator_slot {k : ℕ} (v : Fin (k * 2) → ℂ) (j : Fin k) (t : Fin 2) :
    operator k v (slot j t) = if t = 0 then conj (v (slot j 1)) else -conj (v (slot j 0)) := by
  change (let jt := finProdFinEquiv.symm (finProdFinEquiv (j, t));
    if jt.2 = 0 then conj (v (slot jt.1 1)) else -conj (v (slot jt.1 0))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem operator_even {k : ℕ} (v : Fin (k * 2) → ℂ) (j : Fin k) :
    operator k v (slot j 0) = conj (v (slot j 1)) := by rw [operator_slot]; simp
@[simp] theorem operator_odd {k : ℕ} (v : Fin (k * 2) → ℂ) (j : Fin k) :
    operator k v (slot j 1) = -conj (v (slot j 0)) := by rw [operator_slot]; simp

theorem operator_square (k : ℕ) (v : Fin (k * 2) → ℂ) : operator k (operator k v) = -v := by
  funext i
  obtain ⟨⟨j, t⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := 2)).surjective i
  change operator k (operator k v) (slot j t) = -v (slot j t)
  fin_cases t <;> simp

private lemma continuous_operator (k : ℕ) : Continuous (operator k) := by
  apply continuous_pi; intro i
  obtain ⟨⟨j, t⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := 2)).surjective i
  change Continuous fun v ↦ operator k v (slot j t)
  simp_rw [operator_slot]; split_ifs <;> fun_prop

/-- **A fixed-point-free involution on odd-dimensional complex projective space.**
Pair up $2k$ complex coordinates. Replace each pair $(z,w)$ by $(\bar w,-\bar z)$.
The induced homeomorphism on $\mathbb{CP}^{2k-1}$ has order two and no fixed points
for $k\ge1$. The same coordinate definition also makes sense for the empty space of
lines when $k=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Exercise 3, p. 184, poses the fixed-point-free quotient
map for this formula. Its homeomorphism and involution description are derived here. -/
def twist (k : ℕ) : ℙ ℂ (Fin (k * 2) → ℂ) ≃ₜ ℙ ℂ (Fin (k * 2) → ℂ) :=
  action (operator k) (continuous_operator k) (r := -1) (by norm_num)
    (by simpa using operator_square k)

theorem twist_mk (k : ℕ) (v : Fin (k * 2) → ℂ) (hv : v ≠ 0) :
    twist k (mk ℂ v hv) = mk ℂ (operator k v) (fun e ↦ hv (by
      have eq := operator_square k v; rw [e, map_zero] at eq; exact neg_eq_zero.mp eq.symm)) := by
  exact action_mk ..

@[simp] theorem twist_twice (k : ℕ) (p : ℙ ℂ (Fin (k * 2) → ℂ)) : twist k (twist k p) = p :=
  action_twice ..

theorem twist_ne (k : ℕ) (p : ℙ ℂ (Fin (k * 2) → ℂ)) : twist k p ≠ p := by
  induction p using Projectivization.ind with | h v hv =>
  intro e; rw [twist_mk] at e; obtain ⟨c, he⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp e
  exact not_scalar_of_negative (operator k) (r := -1) (by norm_num)
    (by simpa using operator_square k) v hv c he.symm

-- The parameter here is the number of coordinate pairs, not the projective dimension.
abbrev Lines (k : ℕ) := ℙ ℂ (Fin (k * 2) → ℂ)

/-- **The orbit relation on odd projective space.** Two complex lines have the same
image in the orbit space exactly when they are equal or one is the conjugate-pair image
of the other. This is a second quotient, after passing from nonzero vectors to lines.

Source: Derived here from the free self-map posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.C, Exercise 3, p. 184. The exercise's quotient map is the induced self-map,
not the projection to this orbit space. -/
@[expose] def orbitSetoid (k : ℕ) : Setoid (Lines k) where
  r p q := p = q ∨ twist k p = q
  iseqv := ⟨fun _ ↦ Or.inl rfl, by
    rintro p q (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (twist_twice ..), by
    rintro p q u (rfl | rfl) h
    · exact h
    · rcases h with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (twist_twice ..).symm⟩

abbrev Orbit (k : ℕ) := Quotient (orbitSetoid k)
@[expose] def project (k : ℕ) : C(Lines k, Orbit k) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem project_eq_iff {k : ℕ} (p q : Lines k) : project k p = project k q ↔
    p = q ∨ twist k p = q :=
  Quotient.eq

@[simp] theorem project_twist {k : ℕ} (p : Lines k) : project k (twist k p) = project k p :=
  (project_eq_iff ..).mpr (.inr (twist_twice k p))

private abbrev G := Multiplicative (ZMod 2)
private lemma binary (g : ZMod 2) : g = 0 ∨ g = 1 := by
  fin_cases g <;> first | exact Or.inl rfl | exact Or.inr rfl
@[instance_reducible] private def act (k : ℕ) : MulAction G (Lines k) where
  smul g p := if g.toAdd = 0 then p else twist k p
  one_smul p := by change (if (0 : ZMod 2) = 0 then p else _) = p; rw [ite_eq_left rfl]
  mul_smul a b p := by
    change (if a.toAdd + b.toAdd = 0 then p else twist k p) =
      (if a.toAdd = 0 then (if b.toAdd = 0 then p else twist k p)
       else twist k (if b.toAdd = 0 then p else twist k p))
    rcases binary a.toAdd with ha | ha <;> rcases binary b.toAdd with hb | hb <;>
      simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]

private lemma cover (k : ℕ) : let _ := act k; IsQuotientCoveringMap (project k) G := by
  let _ := act k
  let _ : ContinuousConstSMul G (Lines k) := ⟨fun g ↦ by
    change Continuous fun p ↦ if g.toAdd = 0 then p else twist k p
    split_ifs <;> first | exact continuous_id | exact (twist k).continuous⟩
  let _ : IsCancelSMul G (Lines k) := isCancelSMul_iff_eq_one_of_smul_eq.mpr (by
    intro g p eq; change (if g.toAdd = 0 then p else twist k p) = p at eq
    split_ifs at eq with h
    · exact h
    · exact (twist_ne k p eq).elim)
  have quo : IsQuotientMap (project k) := isQuotientMap_quotient_mk'
  apply quo.isQuotientCoveringMap_of_properlyDiscontinuousSMul
  intro p q; rw [project_eq_iff]; constructor
  · rintro (rfl | eq)
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨Multiplicative.ofAdd 1, ?_⟩; change (if (1 : ZMod 2) = 0 then q else twist k q) = p
      rw [ite_eq_right one_ne_zero, ← eq, twist_twice]
  · rintro ⟨g, eq⟩; change (if g.toAdd = 0 then q else twist k q) = p at eq
    split_ifs at eq
    · exact Or.inl eq.symm
    · exact Or.inr (eq ▸ twist_twice k q)

/-- **Pairing each line with its quaternionic partner gives a double covering.** The
orbit projection of the conjugate-pair involution is a covering map. Every fiber has
exactly two points, represented by a line and its distinct partner. The induced self-map
on projective space, in contrast, is a homeomorphism and has singleton fibers.

Source: Derived here from the coordinate example posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.C, Exercise 3, p. 184, using the covering-action criterion of §1.3,
Proposition 1.40(a), p. 72. -/
theorem double_cover (k : ℕ) : IsCoveringMap (project k) ∧
    ∀ x : Orbit k, Nat.card ((project k) ⁻¹' {x}) = 2 := by
  let _ := act k; have hp := cover k
  refine ⟨hp.isCoveringMap, fun x ↦ ?_⟩
  obtain ⟨p, he⟩ := hp.surjective x
  exact (Nat.card_congr (hp.fiberEquivGroup (⟨p, he⟩ : (project k) ⁻¹' {x}))).trans (by
    change Nat.card (ZMod 2) = 2; simp)

/-- **No continuous choice of a line in every partner pair.** For at least one complex
coordinate pair, the two-sheeted orbit projection has no continuous section. In particular,
the two possible representatives cannot be labeled continuously over the whole orbit space.

Source: Derived here for the involution posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.C, Exercise 3, p. 184, using uniqueness of lifts (§1.3, Proposition 1.34,
p. 62). -/
theorem no_section (k : ℕ) [NeZero k] : ¬∃ s : C(Orbit k, Lines k), RightInverse s (project k) := by
  rintro ⟨s, hs⟩
  let _ : NeZero (k * 2) := ⟨Nat.mul_ne_zero (NeZero.ne k) (by decide)⟩
  let p : Lines k := Classical.arbitrary _
  let z := s (project k p)
  have eq := (double_cover k).1.eq_of_comp_eq (s.continuous.comp (project k).continuous)
    continuous_id
    (funext fun q ↦ hs (project k q)) z (congrArg s (hs (project k p)))
  have at₁ := congrFun eq p; have at₂ := congrFun eq (twist k p)
  change s (project k p) = p at at₁
  change s (project k (twist k p)) = twist k p at at₂
  rw [project_twist] at at₂; exact twist_ne k p (at₂.symm.trans at₁)

/-- **Sheet exchange in a loop of projective pairs.** The endpoint of a lifted loop in
the orbit space decides a two-valued monodromy homomorphism: zero means that the lift
returns to the chosen line, one means that it ends at its partner. We write the target
additive group modulo two multiplicatively. The image of the fundamental group of the
covering space is exactly the kernel.

Source: Derived for A. Hatcher's coordinate involution in
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.C, Exercise 3, p. 184, using §1.3, Proposition 1.40(c), p. 72, for the
orbit-cover quotient of fundamental groups. -/
def exchange {k : ℕ} (p : Lines k) :
    FundamentalGroup (Orbit k) (project k p) →* Multiplicative (ZMod 2) := by
  let _ := act k
  exact MulOpposite.opMulEquiv.symm.toMonoidHom.comp
    ((cover k).fundamentalGroupToMulOpposite (⟨p, rfl⟩ : (project k) ⁻¹' {project k p}))

theorem exchange_surjective {k : ℕ} (p : Lines k) : Surjective (exchange p) := by
  have pos : k ≠ 0 := by
    rintro rfl; apply p.rep_ne_zero; funext i; exact Fin.elim0 i
  let _ : NeZero (k * 2) := ⟨Nat.mul_ne_zero pos (by decide)⟩
  let _ := act k
  exact MulOpposite.opMulEquiv.symm.surjective.comp
    ((cover k).fundamentalGroupToMulOpposite_surjective _)

theorem exchange_kernel {k : ℕ} (p : Lines k) : (exchange p).ker =
    (FundamentalGroup.map (project k) p).range := by
  let _ := act k
  let e : (project k) ⁻¹' {project k p} := ⟨p, rfl⟩
  have eq := ((cover k).ker_fundamentalGroupToMulOpposite e).trans ((cover k).ker_monodromyPerm e)
  ext γ
  change ((cover k).fundamentalGroupToMulOpposite e γ).unop = 1 ↔ _
  rw [← MulOpposite.op_inj]; change γ ∈ ((cover k).fundamentalGroupToMulOpposite e).ker ↔ _
  rw [eq]; have m : FundamentalGroup.mapOfEq (project k) (rfl : project k p = project k p) =
      FundamentalGroup.map (project k) p := by
    apply MonoidHom.ext; intro g; apply CategoryTheory.End.ext
    rw [FundamentalGroup.mapOfEq_apply]; exact Path.Homotopic.Quotient.cast_rfl_rfl _
  exact Iff.of_eq (congrArg (fun f : FundamentalGroup (Lines k) p →* _ ↦ γ ∈ f.range) m)

def closePartnerPath {k : ℕ} {p : Lines k} (γ : Path p (twist k p)) :
    Path (project k p) (project k p) :=
  (γ.map (project k).continuous).cast rfl (project_twist p).symm

theorem exchange_partner {k : ℕ} {p : Lines k} (γ : Path p (twist k p)) :
    exchange p (FundamentalGroup.fromPath (.mk (closePartnerPath γ))) = Multiplicative.ofAdd 1 := by
  let _ := act k
  let e : (project k) ⁻¹' {project k p} := ⟨p, rfl⟩
  apply MulOpposite.op_injective
  change (cover k).fundamentalGroupToMulOpposite e (.of (.mk (closePartnerPath γ))) = _
  apply (cover k).fundamentalGroupToMulOpposite_apply_mk_eq (Γ := γ.toContinuousMap)
  · rfl
  · exact γ.source
  · change γ 1 = if (1 : ZMod 2) = 0 then p else twist k p
    rw [ite_eq_right one_ne_zero, γ.target]

end Projectivization.ConjugatePair
