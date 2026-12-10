/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupGrowthFreeAndSubgroups
public import MathlibExt.GroupTheory.PolynomialGrowth.IsometricImage
public import MathlibExt.GroupTheory.PolynomialGrowth.KernelGrowth
public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerFiniteDimensional
public import MathlibExt.GroupTheory.PolynomialGrowth.LipschitzHarmonicExists
public import MathlibExt.GroupTheory.PolynomialGrowth.NilpotentByCyclic
public import MathlibExt.GroupTheory.PolynomialGrowth.NilpotentSurjectsInt
import Mathlib.GroupTheory.Schreier

/-!
# Gromov's polynomial growth theorem

A finitely generated group of polynomial growth has a nilpotent subgroup of finite index
(M. Gromov, *Groups of polynomial growth and expanding maps*, Publ. Math. IHÉS 53 (1981),
53–73, Main theorem). We follow the proof of B. Kleiner, *A new proof of Gromov's theorem on groups
of polynomial growth*, J. Amer. Math. Soc. 23 (2010), 815–829, in the form given by Y. Shalom and
T. Tao, *A finitary version of Gromov's polynomial growth theorem*, Geom. Funct. Anal. 20 (2010),
1502–1547, and T. Tao, *A proof of Gromov's theorem* (2010).

An infinite group `G` of polynomial growth acts by translation on the finite-dimensional space of
Lipschitz harmonic functions vanishing at the identity, preserving the Lipschitz norm. The image of
the action is virtually nilpotent. If it is infinite, a subgroup of finite index maps onto `ℤ`;
if it is finite, a subgroup of finite index acts on each Lipschitz harmonic function by adding a
constant, and these constants give a map onto `ℤ` unless every Lipschitz harmonic function is
constant, which the existence of a nonconstant one excludes. With a map onto `ℤ`, the kernel has
growth of lower degree, so by induction on the degree it is virtually nilpotent, and then so is
the group.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.exists_finiteIndex_surjective_int`: an infinite group
  of polynomial growth has a subgroup of finite index that maps onto `ℤ`.
* `MathlibExt.GroupTheory.PolynomialGrowthWanted.virtuallyNilpotent_of_hasPolynomialGrowth`:
  Gromov's theorem.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Group

section Helpers

variable {G : Type*} [Group G]

theorem fg_of_generators {ι : Type*} [Finite ι] (P : Generators G ι) : Group.FG G :=
  Group.fg_iff.mpr ⟨Set.range P.val, P.closure_eq_top, Set.finite_range _⟩

/-- A finitely generated group has a generating family indexed by some `Fin m`. -/
theorem exists_generators_fin [hG : Group.FG G] : ∃ m : ℕ, Nonempty (Generators G (Fin m)) := by
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hG
  have : Finite S := hSfin.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  exact ⟨m, ⟨(Generators.ofSet hS).reindex e.symm.surjective⟩⟩

/-- A growth bound of degree `d` passes to finite generating families of a finitely generated
group that embeds into `G`. -/
theorem exists_fin_generators_growth_le {H ι : Type*} [Group H] [Group.FG H] [Finite ι]
    (P : Generators G ι) {C d : ℕ} (hC : ∀ n, P.growth n ≤ C * (n + 1) ^ d)
    (φ : H →* G) (hφ : Function.Injective φ) :
    ∃ (m : ℕ) (Q : Generators H (Fin m)) (C' : ℕ), ∀ n, Q.growth n ≤ C' * (n + 1) ^ d := by
  obtain ⟨m, ⟨Q⟩⟩ := exists_generators_fin (G := H)
  obtain ⟨C', hC'⟩ :=
    Generators.exists_growth_le_of_injective P Q hφ (Generators.finite_wordLength_le P) hC
  exact ⟨m, Q, C', hC'⟩

/-- A nilpotent subgroup of finite index of a subgroup of finite index is a nilpotent subgroup of
finite index of the whole group. -/
theorem exists_finiteIndex_isNilpotent_of_subgroup {H : Subgroup G} [hH : H.FiniteIndex]
    (h : ∃ N : Subgroup H, N.FiniteIndex ∧ IsNilpotent N) :
    ∃ N : Subgroup G, N.FiniteIndex ∧ IsNilpotent N := by
  obtain ⟨N, hN, hnil⟩ := h
  refine ⟨N.map H.subtype, ⟨?_⟩, ?_⟩
  · rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hN.index_ne_zero hH.index_ne_zero
  · exact nilpotent_of_mulEquiv (N.equivMapOfInjective H.subtype H.subtype_injective)

theorem exists_finiteIndex_isNilpotent_of_finite [Finite G] :
    ∃ N : Subgroup G, N.FiniteIndex ∧ IsNilpotent N :=
  ⟨⊥, inferInstance, inferInstance⟩

/-- A generating family whose growth function is bounded generates a finite group. -/
theorem finite_of_growth_le {ι : Type*} [Finite ι] (P : Generators G ι) {C : ℕ}
    (hC : ∀ n, P.growth n ≤ C) : Finite G := by
  by_contra hfin
  have : Infinite G := not_finite_iff_infinite.mp hfin
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq G (C + 1)
  let L := s.sup P.wordLength
  have := P.finite_wordLength_le L
  have hinj : Function.Injective fun x : s =>
      (⟨x.1, Finset.le_sup (f := P.wordLength) x.2⟩ : {g : G // P.wordLength g ≤ L}) :=
    fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at hle
  have := hC L
  unfold Generators.growth at this
  omega

end Helpers


section Harmonic

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- A function invariant under right multiplication by every signed letter is invariant under
right multiplication by every element. -/
theorem apply_mul_eq_of_forall_letter {f : G → ℝ} (h : ∀ x s, f (x * letter P s) = f x)
    (x g : G) : f (x * g) = f x := by
  obtain ⟨l, rfl⟩ := P.wordProd_surjective g
  induction l generalizing x with
  | nil => simp [Generators.wordProd_nil]
  | cons s l ih =>
    obtain ⟨i, b⟩ := s
    rw [Generators.wordProd_cons, ← mul_assoc, ih]
    exact h x (i, b)

/-- **Maximum principle.** A harmonic function that attains its maximum is constant. -/
theorem IsHarmonic.eq_of_isMaxOn [Fintype ι] {f : G → ℝ} (hf : IsHarmonic P f) {x₀ : G}
    (hmax : ∀ x, f x ≤ f x₀) (x : G) : f x = f x₀ := by
  have key : ∀ y, f y = f x₀ → ∀ s, f (y * letter P s) = f x₀ := by
    intro y hy s
    have hsum := hf y
    unfold laplacian at hsum
    have hle : ∀ t ∈ (Finset.univ : Finset (ι × Bool)), f (y * letter P t) - f y ≤ 0 :=
      fun t _ => by rw [hy]; linarith [hmax (y * letter P t)]
    have := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hsum s (Finset.mem_univ s)
    linarith
  have hconst : ∀ g, f (x₀ * g) = f x₀ := by
    intro g
    obtain ⟨l, rfl⟩ := P.wordProd_surjective g
    induction l using List.reverseRecOn with
    | nil => simp [Generators.wordProd_nil]
    | append_singleton l s ih =>
      rw [Generators.wordProd_append, wordProd_singleton_eq_letter, ← mul_assoc]
      exact key _ ih s
  simpa using hconst (x₀⁻¹ * x)

/-- The Lipschitz harmonic functions vanishing at the identity. -/
def lipschitzHarmonicZero [Fintype ι] : Submodule ℝ (G → ℝ) :=
  lipschitzHarmonic P ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : G => ℝ) 1)

variable {P} in
theorem mem_lipschitzHarmonicZero [Fintype ι] {f : G → ℝ} :
    f ∈ lipschitzHarmonicZero P ↔ f ∈ lipschitzHarmonic P ∧ f 1 = 0 :=
  Iff.rfl

/-- The Lipschitz constant `sup_{x, s} |f (x s) - f x|` of a function `f : G → ℝ`
(`0` if there are no letters). -/
noncomputable def lipConst (f : G → ℝ) : ℝ :=
  ⨆ p : G × (ι × Bool), |f (p.1 * letter P p.2) - f p.1|

variable {P}

theorem IsLipschitz.bddAbove {f : G → ℝ} (hf : IsLipschitz P f) :
    BddAbove (Set.range fun p : G × (ι × Bool) => |f (p.1 * letter P p.2) - f p.1|) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, by rintro _ ⟨p, rfl⟩; exact hC p.1 p.2⟩

theorem lipConst_nonneg (f : G → ℝ) : 0 ≤ lipConst P f :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem le_lipConst {f : G → ℝ} (hf : IsLipschitz P f) (x : G) (s : ι × Bool) :
    |f (x * letter P s) - f x| ≤ lipConst P f :=
  le_ciSup (f := fun p : G × (ι × Bool) => |f (p.1 * letter P p.2) - f p.1|) hf.bddAbove (x, s)

theorem lipConst_le {f : G → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x s, |f (x * letter P s) - f x| ≤ C) :
    lipConst P f ≤ C :=
  Real.iSup_le (fun p => h p.1 p.2) hC

theorem lipConst_add_le {f g : G → ℝ} (hf : IsLipschitz P f) (hg : IsLipschitz P g) :
    lipConst P (f + g) ≤ lipConst P f + lipConst P g := by
  refine lipConst_le (add_nonneg (lipConst_nonneg f) (lipConst_nonneg g)) fun x s => ?_
  calc |(f + g) (x * letter P s) - (f + g) x|
      = |(f (x * letter P s) - f x) + (g (x * letter P s) - g x)| := by
        simp only [Pi.add_apply]; ring_nf
    _ ≤ |f (x * letter P s) - f x| + |g (x * letter P s) - g x| := abs_add_le _ _
    _ ≤ _ := add_le_add (le_lipConst hf x s) (le_lipConst hg x s)

theorem lipConst_smul (c : ℝ) (f : G → ℝ) : lipConst P (c • f) = |c| * lipConst P f := by
  unfold lipConst
  rw [Real.mul_iSup_of_nonneg (abs_nonneg c)]
  congr 1
  ext p
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]

theorem lipConst_neg (f : G → ℝ) : lipConst P (-f) = lipConst P f := by
  simpa using lipConst_smul (P := P) (-1) f

theorem eq_zero_of_lipConst_eq_zero {f : G → ℝ} (hf : IsLipschitz P f) (h1 : f 1 = 0)
    (h : lipConst P f = 0) : f = 0 := by
  have hs : ∀ x s, f (x * letter P s) = f x := fun x s => by
    have := le_lipConst hf x s
    rw [h] at this
    linarith [abs_nonneg (f (x * letter P s) - f x), abs_sub_lt_iff.mp (lt_of_le_of_lt this
      (by norm_num : (0 : ℝ) < 1)), abs_le.mp this]
  funext g
  simpa [h1] using apply_mul_eq_of_forall_letter P hs 1 g

end Harmonic

section LipSpace

variable {G ι : Type*} [Group G] [Fintype ι] (P : Generators G ι)

/-- The space of Lipschitz harmonic functions vanishing at the identity, as a type, normed by
the Lipschitz constant. -/
def LipSpace : Type _ := lipschitzHarmonicZero P

noncomputable instance : AddCommGroup (LipSpace P) :=
  inferInstanceAs (AddCommGroup (lipschitzHarmonicZero P))

noncomputable instance : Module ℝ (LipSpace P) :=
  inferInstanceAs (Module ℝ (lipschitzHarmonicZero P))

variable {P}

/-- The underlying function of an element of `LipSpace P`. -/
def LipSpace.val (f : LipSpace P) : G → ℝ := (f : lipschitzHarmonicZero P).1

theorem LipSpace.mem (f : LipSpace P) : f.val ∈ lipschitzHarmonicZero P :=
  (f : lipschitzHarmonicZero P).2

@[ext] theorem LipSpace.ext {f g : LipSpace P} (h : f.val = g.val) : f = g :=
  Subtype.ext h

@[simp] theorem LipSpace.val_add (f g : LipSpace P) : (f + g).val = f.val + g.val := rfl

@[simp] theorem LipSpace.val_smul (c : ℝ) (f : LipSpace P) : (c • f).val = c • f.val := rfl

@[simp] theorem LipSpace.val_zero : (0 : LipSpace P).val = 0 := rfl

@[simp] theorem LipSpace.val_neg (f : LipSpace P) : (-f).val = -f.val := rfl

/-- The Lipschitz constant is a norm on `LipSpace P`. -/
noncomputable def LipSpace.addGroupNorm : AddGroupNorm (LipSpace P) where
  toFun f := lipConst P f.val
  map_zero' := by
    refine le_antisymm (lipConst_le le_rfl fun x s => ?_) (lipConst_nonneg _)
    simp
  add_le' f g := lipConst_add_le f.mem.1.2 g.mem.1.2
  neg' f := lipConst_neg f.val
  eq_zero_of_map_eq_zero' f h := LipSpace.ext (eq_zero_of_lipConst_eq_zero f.mem.1.2 f.mem.2 h)

noncomputable instance : NormedAddCommGroup (LipSpace P) :=
  LipSpace.addGroupNorm.toNormedAddCommGroup

theorem LipSpace.norm_def (f : LipSpace P) : ‖f‖ = lipConst P f.val := rfl

noncomputable instance : NormedSpace ℝ (LipSpace P) where
  norm_smul_le c f := by
    rw [LipSpace.norm_def, LipSpace.norm_def, LipSpace.val_smul, lipConst_smul, Real.norm_eq_abs]

instance [FiniteDimensional ℝ (lipschitzHarmonic P)] : FiniteDimensional ℝ (LipSpace P) :=
  have : FiniteDimensional ℝ (lipschitzHarmonicZero P) :=
    Submodule.finiteDimensional_of_le inf_le_left
  inferInstanceAs (FiniteDimensional ℝ (lipschitzHarmonicZero P))

/-- Translation by `g`, renormalized to vanish at the identity:
`(transl g f) x = f (g⁻¹ x) - f g⁻¹`. -/
def transl (g : G) (f : G → ℝ) : G → ℝ := fun x => f (g⁻¹ * x) - f g⁻¹

theorem transl_mem {f : G → ℝ} (hf : f ∈ lipschitzHarmonicZero P) (g : G) :
    transl g f ∈ lipschitzHarmonicZero P := by
  refine ⟨(lipschitzHarmonic P).sub_mem (comp_mul_left_mem_lipschitzHarmonic hf.1 g⁻¹)
    (const_mem_lipschitzHarmonic P (f g⁻¹)), ?_⟩
  simp [transl]

theorem transl_transl {f : G → ℝ} (g h : G) : transl g (transl h f) = transl (g * h) f := by
  funext x
  simp only [transl, mul_inv_rev, mul_assoc]
  ring

theorem transl_one {f : G → ℝ} (hf : f 1 = 0) : transl 1 f = f := by
  funext x
  simp [transl, hf]

omit [Fintype ι] in
theorem lipConst_transl (f : G → ℝ) (g : G) : lipConst P (transl g f) = lipConst P f := by
  let e : G × (ι × Bool) ≃ G × (ι × Bool) := (Equiv.mulLeft g⁻¹).prodCongr (Equiv.refl _)
  let F : G × (ι × Bool) → ℝ := fun p => |f (p.1 * letter P p.2) - f p.1|
  have h : (fun p : G × (ι × Bool) => |transl g f (p.1 * letter P p.2) - transl g f p.1|) =
      F ∘ e := by
    funext p
    simp [F, e, transl, mul_assoc]
  unfold lipConst
  rw [h]
  exact e.iSup_comp (g := F)

/-- The translation action of `G` on `LipSpace P`, by linear isometries. -/
noncomputable def translIso (g : G) : LipSpace P ≃ₗᵢ[ℝ] LipSpace P where
  toFun f := ⟨transl g f.val, transl_mem f.mem g⟩
  invFun f := ⟨transl g⁻¹ f.val, transl_mem f.mem g⁻¹⟩
  map_add' f h := LipSpace.ext (by
    funext x
    change transl g (f.val + h.val) x = transl g f.val x + transl g h.val x
    simp only [transl, Pi.add_apply]
    ring)
  map_smul' c f := LipSpace.ext (by
    funext x
    change transl g (c • f.val) x = c • transl g f.val x
    simp only [transl, Pi.smul_apply, smul_eq_mul]
    ring)
  left_inv f := LipSpace.ext (by
    change transl g⁻¹ (transl g f.val) = f.val
    rw [transl_transl, inv_mul_cancel, transl_one (f := f.val) f.mem.2])
  right_inv f := LipSpace.ext (by
    change transl g (transl g⁻¹ f.val) = f.val
    rw [transl_transl, mul_inv_cancel, transl_one (f := f.val) f.mem.2])
  norm_map' f := lipConst_transl f.val g

theorem translIso_val (g : G) (f : LipSpace P) : (translIso g f).val = transl g f.val := rfl

variable (P) in
/-- The translation representation of `G` on `LipSpace P`. -/
noncomputable def translRep : G →* (LipSpace P ≃ₗᵢ[ℝ] LipSpace P) where
  toFun := translIso
  map_one' := LinearIsometryEquiv.ext fun f => LipSpace.ext (transl_one (f := f.val) f.mem.2)
  map_mul' g h := LinearIsometryEquiv.ext fun _ => LipSpace.ext (transl_transl g h).symm

theorem translRep_apply_val (g : G) (f : LipSpace P) :
    (translRep P g f).val = transl g f.val := rfl

end LipSpace

section MainStep

variable {G : Type*} [Group G]

/-- A Lipschitz harmonic function vanishing at the identity that is invariant under left
multiplication by a subgroup of finite index is zero. -/
theorem LipSpace.val_eq_zero_of_invariant {ι : Type*} [Fintype ι] {P : Generators G ι}
    (K : Subgroup G) [K.FiniteIndex]
    (f : LipSpace P) (hf : ∀ k ∈ K, ∀ x, f.val (k * x) = f.val x) : f.val = 0 := by
  classical
  let F : G ⧸ K → ℝ := fun q => f.val (q.out)⁻¹
  have hF : ∀ x, f.val x = F (QuotientGroup.mk x⁻¹) := by
    intro x
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x⁻¹
    simp only [F, hk, mul_inv_rev, inv_inv]
    exact (hf _ (K.inv_mem k.2) x).symm
  obtain ⟨q₀, -, hq₀⟩ :=
    Set.exists_max_image Set.univ F Set.finite_univ ⟨QuotientGroup.mk 1, trivial⟩
  have hmax : ∀ x, f.val x ≤ f.val (q₀.out)⁻¹ := fun x => (hF x).trans_le (hq₀ _ trivial)
  funext x
  rw [f.mem.1.1.eq_of_isMaxOn P hmax x, ← f.mem.1.1.eq_of_isMaxOn P hmax 1]
  exact f.mem.2

/-- **An infinite group of polynomial growth virtually maps onto `ℤ`.** If `P` is a finite
generating family of polynomial growth of an infinite group `G`, then `G` has a subgroup of finite
index with a surjective homomorphism onto `ℤ`. -/
theorem exists_finiteIndex_surjective_int {ι : Type*} [Finite ι] (P : Generators G ι)
    (hP : P.HasPolynomialGrowth) [Infinite G] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ := by
  classical
  let := Fintype.ofFinite ι
  have := finiteDimensional_lipschitzHarmonic P hP
  have : Group.FG G := fg_of_generators P
  obtain ⟨H, hH, hnil⟩ := exists_finiteIndex_isNilpotent_map_of_isometry P hP (translRep P)
  have : Group.FG H := Subgroup.fg_of_index_ne_zero H
  let ψ := (translRep P).subgroupMap H
  have hψ : Function.Surjective ψ := (translRep P).subgroupMap_surjective H
  by_cases hinf : Infinite (H.map (translRep P))
  · have : Group.FG (H.map (translRep P)) := Group.fg_of_surjective hψ
    obtain ⟨χ, hχ⟩ := exists_surjective_int_of_isNilpotent (N := H.map (translRep P))
    exact ⟨H, hH, χ.comp ψ, hχ.comp hψ⟩
  have hfin : Finite (H.map (translRep P)) := not_infinite_iff_finite.mp hinf
  let K : Subgroup G := ψ.ker.map H.subtype
  have hKfi : K.FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype, Subgroup.index_ker]
    refine mul_ne_zero ?_ hH.index_ne_zero
    exact Nat.card_pos.ne'
  have hK1 : ∀ k ∈ K, translRep P k = 1 := by
    rintro _ ⟨k, hk, rfl⟩
    exact congrArg Subtype.val (show ψ k = 1 from hk)
  have hshift : ∀ f : LipSpace P, ∀ k ∈ K, ∀ x, f.val (k⁻¹ * x) = f.val x + f.val k⁻¹ := by
    intro f k hk x
    have := congrArg (fun f : LipSpace P => f.val x) (LinearIsometryEquiv.congr_fun (hK1 k hk) f)
    simp only [translRep_apply_val, transl, LinearIsometryEquiv.coe_one, id_eq] at this
    linarith
  by_cases hc : ∃ f : LipSpace P, ∃ k ∈ K, f.val k⁻¹ ≠ 0
  · obtain ⟨f, k₀, hk₀, hne⟩ := hc
    let χ : K →* Multiplicative ℝ :=
      { toFun := fun k => Multiplicative.ofAdd (f.val (k : G)⁻¹)
        map_one' := by simpa using f.mem.2
        map_mul' := fun a b => by
          simp only [Subgroup.coe_mul, mul_inv_rev, ← ofAdd_add]
          rw [hshift f b b.2] }
    have := hKfi
    have : Group.FG K := Subgroup.fg_of_index_ne_zero K
    have : Group.FG χ.range := Group.fg_of_surjective χ.rangeRestrict_surjective
    have ha : χ ⟨k₀, hk₀⟩ ≠ 1 := by simpa [χ] using hne
    have : Infinite χ.range := by
      refine Infinite.of_injective
        (fun n : ℕ => (⟨χ ⟨k₀, hk₀⟩ ^ n, χ.range.pow_mem ⟨_, rfl⟩ n⟩ : χ.range)) ?_
      intro m n hmn
      have h := congrArg (fun z : χ.range => Multiplicative.toAdd (z : Multiplicative ℝ)) hmn
      simp only [toAdd_pow, nsmul_eq_mul] at h
      have hne' : Multiplicative.toAdd (χ ⟨k₀, hk₀⟩) ≠ 0 := by simpa using ha
      exact_mod_cast mul_right_cancel₀ hne' h
    obtain ⟨θ, hθ⟩ := exists_surjective_int_of_isNilpotent (N := χ.range)
    exact ⟨K, hKfi, θ.comp χ.rangeRestrict, hθ.comp χ.rangeRestrict_surjective⟩
  push Not at hc
  exfalso
  have := hKfi
  have hzero : ∀ f : LipSpace P, f.val = 0 := fun f =>
    LipSpace.val_eq_zero_of_invariant K f fun k hk x => by
      have := hshift f k⁻¹ (K.inv_mem hk) x
      rw [hc f k⁻¹ (K.inv_mem hk), add_zero, inv_inv] at this
      exact this
  obtain ⟨u, hu, x, y, hxy⟩ := exists_nonconstant_mem_lipschitzHarmonic P hP
  let f : LipSpace P :=
    ⟨u - fun _ => u 1, (lipschitzHarmonic P).sub_mem hu (const_mem_lipschitzHarmonic P (u 1)),
      by simp⟩
  have h := hzero f
  have hx := congrFun h x
  have hy := congrFun h y
  simp only [f, LipSpace.val, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hx hy
  exact hxy (hx.trans hy.symm)

end MainStep

section Induction

universe u

/-- Gromov's theorem for growth of degree `d`, by induction on `d`. -/
theorem exists_finiteIndex_isNilpotent_of_growth_le :
    ∀ (d : ℕ) {G : Type u} [Group G] {m : ℕ} (P : Generators G (Fin m)) {C : ℕ},
      (∀ n, P.growth n ≤ C * (n + 1) ^ d) → ∃ H : Subgroup G, H.FiniteIndex ∧ IsNilpotent H
  | 0, G, _, m, P, C, hC => by
    have : Finite G := finite_of_growth_le P (C := C) fun n => by simpa using hC n
    exact exists_finiteIndex_isNilpotent_of_finite
  | d + 1, G, _, m, P, C, hC => by
    by_cases hfin : Finite G
    · exact exists_finiteIndex_isNilpotent_of_finite
    have : Infinite G := not_finite_iff_infinite.mp hfin
    have hP : P.HasPolynomialGrowth := ⟨P.finite_wordLength_le, C, d + 1, hC⟩
    obtain ⟨H, hH, φ, hφ⟩ := exists_finiteIndex_surjective_int P hP
    have : Group.FG G := fg_of_generators P
    have : Group.FG H := Subgroup.fg_of_index_ne_zero H
    obtain ⟨m', Q, C', hQ⟩ := exists_fin_generators_growth_le P hC H.subtype H.subtype_injective
    obtain ⟨m'', R, C'', hR⟩ := exists_generators_ker_growth_le Q hQ φ hφ
    have : Group.FG φ.ker := fg_of_generators R
    have hK := exists_finiteIndex_isNilpotent_of_growth_le d R hR
    have hQP : Q.HasPolynomialGrowth := ⟨Q.finite_wordLength_le, C', d + 1, hQ⟩
    exact exists_finiteIndex_isNilpotent_of_subgroup
      (exists_finiteIndex_isNilpotent_of_ker Q hQP φ hφ hK)

end Induction

end MathlibExt.GroupTheory.PolynomialGrowth

namespace MathlibExt.GroupTheory.PolynomialGrowthWanted

open MathlibExt.GroupTheory.PolynomialGrowth

/-- **Gromov's polynomial growth theorem.** If a group `G` has a finite generating family `P` of
polynomial growth, then `G` has a nilpotent subgroup of finite index (Gromov, *Groups of polynomial
growth and expanding maps*, Publ. Math. IHÉS 53 (1981), Main theorem, p. 54; proof in §8). The
proof follows Kleiner (J. Amer. Math. Soc. 23 (2010)) in the form of Shalom and Tao. -/
theorem virtuallyNilpotent_of_hasPolynomialGrowth {G ι : Type*} [Group G] [Finite ι]
    (P : Group.Generators G ι) (h : P.HasPolynomialGrowth) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
  obtain ⟨-, C, d, hC⟩ := h
  have : Group.FG G := fg_of_generators P
  obtain ⟨m, Q, C', hQ⟩ :=
    exists_fin_generators_growth_le P hC (MonoidHom.id G) Function.injective_id
  exact exists_finiteIndex_isNilpotent_of_growth_le d Q hQ

end MathlibExt.GroupTheory.PolynomialGrowthWanted
