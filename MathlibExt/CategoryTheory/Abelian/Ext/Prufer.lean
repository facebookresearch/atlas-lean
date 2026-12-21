/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Tactic

/-!
# The integral Ext group of the Prüfer group

The $p$-primary subgroup of $\mathbb Q/\mathbb Z$ has integral first Ext group $\mathbb Z_p$.
Use the rational coefficient sequence and its connecting homomorphism to normalize the
coordinate: restricting that sequence to the primary subgroup gives the class of one. Finite
cyclic subgroups read the residues of a class, and pullback acts by multiplication in these
coordinates. These are algebraic Ext groups, with no topology imposed on an extension.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.F,
  Examples 3F.2, 3F.6 and 3F.10, pp. 311, 313–316; Proposition 3F.11, p. 317; and Exercises 3
  and 5, p. 320. Exercise 5 asks for the rational-character cokernel and its application to the
  Prüfer group; Exercise 3 asks for vanishing with rational coefficients. Page numbers are printed.
-/

open CategoryTheory Abelian Limits

universe w

noncomputable section

namespace AddCommGrpCat.Prufer

local notation "D" => AddCircle (1 : ℚ)
local macro "P " p:term:arg : term => `(↥(AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) $p))
local notation "Z" => AddCommGrpCat.of ℤ
local notation "Q" => AddCommGrpCat.of ℚ
local notation "Circ" => AddCommGrpCat.of D

section Stages

variable (p : ℕ) [NeZero p]

private lemma order_frac (n : ℕ) : addOrderOf (↑(1 / (p : ℚ) ^ n : ℚ) : D) = p ^ n := by
  simpa using AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := p ^ n) (pow_pos (NeZero.pos p) n)

private def generator (n : ℕ) : P p :=
  ⟨↑(1 / (p : ℚ) ^ n : ℚ), n, addOrderOf_dvd_iff_nsmul_eq_zero.mp ((order_frac p n) ▸ dvd_rfl)⟩

private lemma generator_order (n : ℕ) : addOrderOf (generator p n) = p ^ n :=
  (AddSubgroup.addOrderOf_coe _).symm.trans (order_frac p n)

private lemma generator_killed (n : ℕ) : p ^ n • generator p n = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp ((generator_order p n) ▸ dvd_rfl)

private lemma generator_compat (n k : ℕ) : p ^ k • generator p (n + k) = generator p n := by
  apply Subtype.ext
  change p ^ k • (↑(1 / (p : ℚ) ^ (n + k) : ℚ) : D) = ↑(1 / (p : ℚ) ^ n : ℚ)
  rw [← AddCircle.coe_nsmul]; congr 1
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [nsmul_eq_mul, Nat.cast_pow, pow_add]; field_simp

/-- **Finite cyclic stages in the rational circle.**
For a positive integer $p$ and $n\ge0$, the homomorphism from $\mathbb Z/p^n$ to the
subgroup of $\mathbb Q/\mathbb Z$ killed elementwise by powers of $p$ sends the class of
$a$ to the class of $a/p^n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=320),
online edition, §3.F, Example 3F.2, p. 311, for the cyclic inclusions and their rational-circle
model at a prime. The extension to arbitrary positive multipliers is derived here. -/
public def cyclicStage (n : ℕ) : ZMod (p ^ n) →+ P p :=
  let φ := ZMod.lift (p ^ n) ⟨CharacterModule.int.divByNat (p ^ n),
    CharacterModule.int.divByNat_self (p ^ n)⟩
  φ.codRestrict _ (fun x ↦ ⟨n, by
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero (p ^ n) x, map_zero]⟩)

private lemma stage_cast (n : ℕ) (a : ℤ) :
    cyclicStage p n (a : ZMod (p ^ n)) = a • generator p n := by
  apply Subtype.ext
  change ZMod.lift _ _ _ = _
  rw [ZMod.lift_coe]
  change a • (↑((↑(p ^ n) : ℚ)⁻¹) : D) = a • (↑(1 / (p : ℚ) ^ n : ℚ) : D)
  simp [one_div]

private lemma stage_nat (n a : ℕ) : cyclicStage p n a = a • generator p n := by
  simpa using stage_cast p n (a : ℤ)

/-- **Rational representatives of cyclic-stage elements.**
For $p>0$ the image of the class of an integer $a$ at stage $n$ is represented in
$\mathbb Q/\mathbb Z$ by the fraction $a/p^n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=320),
online edition, §3.F, Example 3F.2, p. 311, for the prime-power denominator model. The
formula for an arbitrary positive base is derived here. -/
public theorem cyclicStage_intCast (n : ℕ) (a : ℤ) :
    (cyclicStage p n (a : ZMod (p ^ n))).val = (↑((a : ℚ) / (p : ℚ) ^ n) : D) := by
  rw [stage_cast]
  change a • (↑(1 / (p : ℚ) ^ n : ℚ) : D) = _
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div]

private lemma stage_injective (n : ℕ) : Function.Injective (cyclicStage p n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective a
  rw [stage_cast] at ha
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    ((generator_order p n) ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr ha)

private lemma stage_surj (x : P p) (n : ℕ) (hx : p ^ n • x = 0) : ∃ a, cyclicStage p n a = x := by
  have hq : p ^ n • x.val = 0 := congrArg Subtype.val hx
  obtain ⟨k, _, hk⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (pow_pos (NeZero.pos p) n)).mp hq
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  rw [stage_nat]; apply Subtype.ext
  change k • (↑(1 / (p : ℚ) ^ n : ℚ) : D) = x.val
  rw [← hk, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_one]; congr 1; ring

/-- **The image of the finite cyclic stage.**
For $p>0$, the map $\mathbb Z/p^n\to\mathbb Q/\mathbb Z$ given by $a\mapsto a/p^n$ embeds its
source. Its image in the subgroup of elements killed by powers of $p$ consists precisely of
the elements killed by $p^n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=320),
online edition, §3.F, Example 3F.2, p. 311, for the finite stages at a prime. The image
criterion in these coordinates and the extension to arbitrary positive $p$ are derived here. -/
public theorem cyclicStage_injective_range (n : ℕ) : Function.Injective (cyclicStage p n) ∧
    (cyclicStage p n).range = (nsmulAddMonoidHom (α := P p) (p ^ n)).ker := by
  refine ⟨stage_injective p n, ?_⟩
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    change p ^ n • cyclicStage p n a = 0
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero (p ^ n) a, map_zero]
  · exact stage_surj p x n

private lemma all_stage (x : P p) : ∃ n a, cyclicStage p n a = x := by
  obtain ⟨n, h⟩ := x.prop
  exact ⟨n, stage_surj p x n (Subtype.ext h)⟩

private lemma compat (n k a : ℕ) : p ^ k • cyclicStage p (n + k) a = cyclicStage p n a := by
  rw [stage_nat, stage_nat, smul_comm, generator_compat]

end Stages

variable (p : ℕ) [Fact p.Prime]

private def coeff (f : AddMonoid.End (P p)) (n : ℕ) : ZMod (p ^ n) :=
  (stage_surj p (f (generator p n)) n (by rw [← map_nsmul, generator_killed, map_zero])).choose

private lemma coeff_spec (f : AddMonoid.End (P p)) (n : ℕ) :
    cyclicStage p n (coeff p f n) = f (generator p n) :=
  (stage_surj p (f (generator p n)) n (by rw [← map_nsmul, generator_killed, map_zero])).choose_spec

private lemma apply_stage (f : AddMonoid.End (P p)) (n : ℕ) (a : ZMod (p ^ n)) :
    f (cyclicStage p n a) = cyclicStage p n (coeff p f n * a) := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [stage_cast, map_zsmul, ← coeff_spec, ← map_zsmul (cyclicStage p n), zsmul_eq_mul, mul_comm]

private def readStage (n : ℕ) : AddMonoid.End (P p) →+* ZMod (p ^ n) where
  toFun f := coeff p f n
  map_zero' := (stage_injective p n) (by rw [coeff_spec, map_zero]; rfl)
  map_one' := (stage_injective p n) (by
    rw [coeff_spec, ← Nat.cast_one (R := ZMod (p ^ n)), stage_nat, one_smul]; rfl)
  map_add' f g := (stage_injective p n) (by rw [coeff_spec, map_add, coeff_spec, coeff_spec]; rfl)
  map_mul' f g := (stage_injective p n) (by rw [coeff_spec, ← apply_stage, coeff_spec]; rfl)

private lemma read_compat (i j : ℕ) (h : i ≤ j) :
    (ZMod.castHom (pow_dvd_pow p h) _).comp (readStage p j) = readStage p i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  ext f
  change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ i)) (coeff p f (i + k)) = coeff p f i
  let a := (coeff p f (i + k)).val
  have ha : (a : ZMod (p ^ (i + k))) = _ := ZMod.natCast_zmod_val _
  rw [← ha, map_natCast]; apply stage_injective p i
  rw [← compat p i k a, ha, coeff_spec, coeff_spec, ← map_nsmul, generator_compat]

private def readAdic : AddMonoid.End (P p) →+* ℤ_[p] := PadicInt.lift (read_compat p)

private lemma read_spec (f : AddMonoid.End (P p)) (n : ℕ) :
    PadicInt.toZModPow n (readAdic p f) = coeff p f n :=
  RingHom.congr_fun (PadicInt.lift_spec (read_compat p) n) f

omit [Fact p.Prime] in
private lemma killed (x : P p) : ∃ n : ℕ, p ^ n • x = 0 := by
  obtain ⟨n, h⟩ := x.prop; exact ⟨n, Subtype.ext h⟩

private def scale (b : ℤ_[p]) (x : P p) := b.appr (Nat.find (killed p x)) • x

private lemma scale_stage (b : ℤ_[p]) (x : P p) (n : ℕ) (hn : p ^ n • x = 0) :
    scale p b x = b.appr n • x := by
  let i := Nat.find (killed p x)
  have hi : p ^ i • x = 0 := Nat.find_spec (killed p x)
  have hle : i ≤ n := Nat.find_min' (killed p x) hn
  apply nsmul_eq_nsmul_iff_modEq.mpr
  apply Nat.ModEq.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hi)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  change PadicInt.toZModPow i b = (b.appr n : ZMod (p ^ i))
  rw [← PadicInt.cast_toZModPow i n hle]
  change ZMod.castHom (pow_dvd_pow p hle) _ ((b.appr n : ℕ) : ZMod (p ^ n)) = _
  rw [map_natCast]

omit [Fact p.Prime] in
private lemma kill_mono (x : P p) {i n : ℕ} (h : i ≤ n) (hx : p ^ i • x = 0) : p ^ n • x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul, hx, smul_zero]

private def scaleEnd (b : ℤ_[p]) : AddMonoid.End (P p) := AddMonoidHom.mk' (scale p b) (by
  intro x y
  obtain ⟨i, hi⟩ := killed p x
  obtain ⟨j, hj⟩ := killed p y
  let n := max i j
  have hx := kill_mono p x (n := n) (le_max_left _ _) hi
  have hy := kill_mono p y (n := n) (le_max_right _ _) hj
  have hxy : p ^ n • (x + y) = 0 := by rw [nsmul_add, hx, hy, add_zero]
  rw [scale_stage p b _ _ hxy, scale_stage p b _ _ hx, scale_stage p b _ _ hy, nsmul_add])

private lemma read_scale (b : ℤ_[p]) : readAdic p (scaleEnd p b) = b := by
  apply PadicInt.ext_of_toZModPow.mp; intro n
  rw [read_spec]; apply stage_injective p n; rw [coeff_spec]
  change scale p b (generator p n) = cyclicStage p n (b.appr n)
  rw [stage_nat, scale_stage p b _ _ (generator_killed p n)]

/-- **Endomorphisms of the Prüfer group as $p$-adic integers.**
For a prime $p$, the endomorphism ring of the $p$-primary subgroup of $\mathbb Q/\mathbb Z$
is isomorphic to $\mathbb Z_p$. Multiplication on the endomorphism side is composition.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Examples 3F.2 and 3F.6, pp. 311 and 313–314, for the cyclic stages
and the inverse system of residue rings. The endomorphism-ring identification is derived here. -/
public def endEquiv : AddMonoid.End (P p) ≃+* ℤ_[p] := RingEquiv.ofBijective (readAdic p) ⟨by
  intro f g h; apply AddMonoidHom.ext; intro x
  obtain ⟨n, a, rfl⟩ := all_stage p x
  have hr := congrArg (PadicInt.toZModPow n) h
  rw [read_spec, read_spec] at hr
  exact (apply_stage p f n a).trans ((congrArg (fun b ↦ cyclicStage p n (b * a)) hr).trans
    (apply_stage p g n a).symm), fun b ↦ ⟨_, read_scale p b⟩⟩

/-- **Finite residues are the scalars on the cyclic stages.**
Let $p$ be prime. If an endomorphism $f$ of the Prüfer group corresponds to $b\in\mathbb Z_p$,
then on the copy of $\mathbb Z/p^n$ generated by $1/p^n$ it acts by multiplying by the residue
of $b$ modulo $p^n$, for every $n\ge0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=323),
online edition, §3.F, Example 3F.6, pp. 313–314, for reduction of $p$-adic integers.
The formula for the endomorphism action is derived here. -/
public theorem endEquiv_apply_stage (f : AddMonoid.End (P p)) (n : ℕ) (a : ZMod (p ^ n)) :
    f (cyclicStage p n a) = cyclicStage p n (PadicInt.toZModPow n (endEquiv p f) * a) := by
  rw [show PadicInt.toZModPow n (endEquiv p f) = _ from read_spec p f n]
  exact apply_stage p f n a

private lemma prufer_torsion (a : P p) : IsOfFinAddOrder a := by
  obtain ⟨n, h⟩ := killed p a
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _, h⟩

private def rationalSequence : ShortComplex AddCommGrpCat.{0} := ShortComplex.mk
  (ofHom (Int.castAddHom ℚ)) (ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))) (by
    apply ConcreteCategory.hom_ext; intro z
    change (↑((z : ℤ) : ℚ) : D) = 0
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨z, by simp⟩)

private lemma rational_shortExact : rationalSequence.ShortExact where
  exact := ShortComplex.ab_exact_iff_range_eq_ker.mpr (by
    change (Int.castAddHom ℚ).range = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).ker
    rw [Int.range_castAddHom, QuotientAddGroup.ker_mk'])
  mono_f := (mono_iff_injective _).mpr (Int.cast_injective (α := ℚ))
  epi_g := (epi_iff_surjective _).mpr
    (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)))

variable [HasExt.{w} AddCommGrpCat.{0}]

/-- **The extension class of the rational quotient by the integers.**
The inclusion $\mathbb Z\to\mathbb Q$ and quotient $\mathbb Q\to\mathbb Q/\mathbb Z$
give a class in $\operatorname{Ext}^1_{\mathbb Z}(\mathbb Q/\mathbb Z,\mathbb Z)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=329),
online edition, §3.F, Exercise 5, p. 320, for the rational quotient in the character cokernel.
Here the rational sequence is represented by its class in categorical Ext. -/
public def rationalClass : Ext.{w} Circ Z 1 := rational_shortExact.extClass

private abbrev connecting (A : AddCommGrpCat.{0}) : (A ⟶ Circ) →+ Ext.{w} A Z 1 :=
  (rational_shortExact.extClass.postcomp A (by decide : 0 + 1 = 1)).comp
    Ext.addEquiv₀.symm.toAddMonoidHom

private lemma connecting_onto (A : AddCommGrpCat.{0}) : Function.Surjective (connecting A) := by
  intro e
  have h : e.comp (Ext.mk₀ rationalSequence.f) (add_zero 1) = 0 :=
    Ext.eq_zero_of_injective (I := Q) _
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ A rational_shortExact e h (by decide : 0 + 1 = 1)
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  exact ⟨f, hx⟩

private lemma connecting_inj (A : AddCommGrpCat.{0}) (hA : ∀ a : A, IsOfFinAddOrder a) :
    Function.Injective (connecting A) := by
  apply (connecting A).ker_eq_bot_iff.mp; apply (AddSubgroup.eq_bot_iff_forall _).mpr; intro f hf
  obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ A rational_shortExact (Ext.mk₀ f) rfl hf
  obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective v
  have hg : g = 0 := by
    apply ConcreteCategory.hom_ext; intro a
    let q : A ⟶ Q := g
    exact (isOfFinAddOrder_iff_eq_zero (q.hom a)).mp (AddCommGroup.le_comap_torsion q.hom (hA a))
  subst g
  simp only [map_zero, Ext.zero_comp] at hv
  exact (Ext.mk₀_bijective.{w} A Circ).injective (hv.symm.trans (Ext.mk₀_zero A Circ).symm)

/-- **Integral extensions of torsion groups as rational-circle characters.**
For a torsion abelian group $A$, pulling the rational coefficient sequence back along
characters $A\to\mathbb Q/\mathbb Z$ identifies the character group additively with
$\operatorname{Ext}^1_{\mathbb Z}(A,\mathbb Z)$. No bounded exponent is assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=329),
online edition, §3.F, Exercise 5, p. 320, poses the rational-character cokernel calculation
and its application to the Prüfer group; Proposition 3F.11, p. 317, gives the Hom–Ext sequence.
For torsion $A$ the rational Hom term vanishes, yielding the normalized identification here. -/
public def characterEquiv (A : AddCommGrpCat.{0}) (hA : ∀ a : A, IsOfFinAddOrder a) :
    (A →+ D) ≃+ Ext.{w} A Z 1 :=
  homAddEquiv.symm.trans
    (AddEquiv.ofBijective (connecting A) ⟨connecting_inj A hA, connecting_onto A⟩)

/-- **Pulling back a torsion-group extension precomposes its character.**
For a homomorphism $u:A\to B$ of torsion abelian groups and a character $f:B\to\mathbb Q/\mathbb Z$,
pulling back the integral extension classified by $f$ gives the extension classified by $f\circ u$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=326),
online edition, §3.F, Proposition 3F.11, p. 317, for the Hom–Ext sequence. Naturality of
the rational-character identification is derived here. -/
public theorem character_pullback {A B : AddCommGrpCat.{0}} (hA : ∀ a : A, IsOfFinAddOrder a)
    (hB : ∀ b : B, IsOfFinAddOrder b) (u : A ⟶ B) (f : B →+ D) :
    (Ext.mk₀ u).comp (characterEquiv B hB f) rfl = characterEquiv A hA (f.comp u.hom) := by
  let g : B ⟶ Circ := ofHom f
  let c : Ext.{w} Circ Z 1 := rationalClass
  change (Ext.mk₀ u).comp ((Ext.mk₀ g).comp c rfl) rfl = (Ext.mk₀ (u ≫ g)).comp c rfl
  exact Ext.mk₀_comp_mk₀_assoc u g c

private def characterEnd : (P p →+ D) ≃+ AddMonoid.End (P p) where
  toFun f := f.codRestrict _ (fun x ↦ by
    obtain ⟨n, h⟩ := killed p x
    exact ⟨n, (f.map_nsmul ..).symm.trans ((congrArg f h).trans f.map_zero)⟩)
  invFun f := (AddCommGroup.primaryComponent D p).subtype.comp f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **The first integral Ext group of the Prüfer group.**
Let $p$ be prime and $C_{p^\infty}$ be the subgroup of $\mathbb Q/\mathbb Z$ of elements
annihilated by some power of $p$. Then $\operatorname{Ext}^1_{\mathbb Z}(C_{p^\infty},\mathbb Z)$
is isomorphic to the additive group of the $p$-adic integers.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=325),
online edition, §3.F, Example 3F.10 and the discussion following it, pp. 315–316, especially
the Ext computation on p. 316. -/
public def extEquiv : Ext.{w} (of (P p)) Z 1 ≃+ ℤ_[p] :=
  (characterEquiv _ (prufer_torsion p)).symm.trans ((characterEnd p).trans (endEquiv p).toAddEquiv)

private lemma extEquiv_character (g : P p →+ D) :
    extEquiv p (characterEquiv (of (P p)) (prufer_torsion p) g) = endEquiv p (characterEnd p g) :=
  congrArg (fun h ↦ endEquiv p (characterEnd p h))
    ((characterEquiv (of (P p)) (prufer_torsion p)).symm_apply_apply g)

/-- **The rational extension restricts to the class of one.**
For any prime $p$, pull $0\to\mathbb Z\to\mathbb Q\to\mathbb Q/\mathbb Z\to0$ back along
the inclusion $C_{p^\infty}\hookrightarrow\mathbb Q/\mathbb Z$. The resulting extension of
the Prüfer group by $\mathbb Z$ has $p$-adic coordinate $1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=325),
online edition, §3.F, p. 316, for the Prüfer Ext group, and Proposition 3F.11, p. 317,
for the coefficient sequence. This normalization of the isomorphism is derived here. -/
public theorem extEquiv_rationalClass :
    extEquiv p ((Ext.mk₀ (ofHom (AddCommGroup.primaryComponent D p).subtype)).comp
      rationalClass rfl) = 1 :=
  (extEquiv_character p _).trans (endEquiv p).map_one

/-- **Pullback of a Prüfer extension multiplies its $p$-adic coordinate.**
For a prime $p$, an integral extension class of $C_{p^\infty}$ with coordinate $b$ pulls
back along an endomorphism with coordinate $a$ to the class whose coordinate is $ba$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=325),
online edition, §3.F, Example 3F.10 and the subsequent Ext calculation, pp. 315–316.
The functorial coordinate formula under all endomorphisms is derived here. -/
public theorem extEquiv_pullback (f : AddMonoid.End (P p)) (e : Ext.{w} (of (P p)) Z 1) :
    extEquiv p ((Ext.mk₀ (ofHom f)).comp e rfl) = extEquiv p e * endEquiv p f := by
  obtain ⟨g, rfl⟩ := (characterEquiv (of (P p)) (prufer_torsion p)).surjective e
  rw [character_pullback (prufer_torsion p) (prufer_torsion p), extEquiv_character,
    extEquiv_character, ← map_mul]
  rfl

/-- **When a Prüfer extension splits on a finite cyclic subgroup.**
Let $p$ be prime, and let $e$ be an integral first Ext class of $C_{p^\infty}$. Its
restriction to the subgroup generated by $1/p^n$ is zero if and only if the $p$-adic
coordinate of $e$ is zero modulo $p^n$. This includes the trivial stage $n=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=324),
online edition, §3.F, Example 3F.10, pp. 315–316, for the finite cyclic restriction maps
and the inverse limit of the residues. The criterion for individual extension classes in
these coordinates is derived here. -/
public theorem restrict_eq_zero_iff (n : ℕ) (e : Ext.{w} (of (P p)) Z 1) :
    (Ext.mk₀ (ofHom (cyclicStage p n))).comp e rfl = 0 ↔
      PadicInt.toZModPow n (extEquiv p e) = 0 := by
  let A := of (ZMod (p ^ n))
  have hA : ∀ x : A, IsOfFinAddOrder x := fun _ ↦ isOfFinAddOrder_of_finite _
  obtain ⟨g, rfl⟩ := (characterEquiv (of (P p)) (prufer_torsion p)).surjective e
  let f := characterEnd p g
  rw [extEquiv_character, show (Ext.mk₀ (ofHom (cyclicStage p n))).comp
      (characterEquiv (of (P p)) (prufer_torsion p) g) rfl =
    characterEquiv A hA (g.comp (cyclicStage p n)) from
      character_pullback hA (prufer_torsion p) _ g,
    (characterEquiv A hA).map_eq_zero_iff, show PadicInt.toZModPow n (endEquiv p f) = _ from
      read_spec p f n]
  constructor
  · intro h; apply stage_injective p n; rw [coeff_spec, map_zero]; apply Subtype.ext
    have h₁ := DFunLike.congr_fun h (1 : ZMod (p ^ n))
    change g (cyclicStage p n 1) = 0 at h₁
    rwa [← Nat.cast_one (R := ZMod (p ^ n)), stage_nat, one_smul] at h₁
  · intro h; ext x
    have hx := apply_stage p f n x
    rw [h, zero_mul, map_zero] at hx
    exact congrArg Subtype.val hx

end AddCommGrpCat.Prufer

end
