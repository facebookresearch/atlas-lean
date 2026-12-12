/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-!
# Descent of degree-two classes in a finite Galois tower

## References

* J. S. Milne, *Class Field Theory*, II, Example 1.36.
-/
namespace groupCohomology
open CategoryTheory Rep
universe u
variable {k G : Type} [CommRing k] [Group G] (A : Rep k G) (H : Subgroup G) [H.Normal]
private abbrev q :=
  QuotientGroup.mk' H

private noncomputable def sec (a : G ⧸ H) : G := by
  classical exact if a = 1 then 1 else a.out

private lemma secq (a : G ⧸ H) : q H (sec H a) = a := by
  classical
  by_cases h : a = 1
  · simp [sec, h, q]
  · simp [sec, h, q]

private lemma sec1 : sec H (1 : G ⧸ H) = 1 := by simp [sec]

private lemma rem_h (x : G) : (sec H (q H x))⁻¹ * x ∈ H := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  change (q H (sec H (q H x)))⁻¹ * q H x = 1; rw [secq, inv_mul_cancel]

private def del (b : G → A) (x y : G) :=
  A.ρ x (b y) - b (x * y) + b x

private def coc (f : G → G → A) :=
  ∀ x y z, f (x * y) z + f x y = A.ρ x (f y z) + f x (y * z)

private def curve (z : cocycles₂ A) (x y : G) : A :=
  z (x, y)

private lemma cc (z : cocycles₂ A) : coc A (curve A z) :=
  (mem_cocycles₂_iff _).mp z.2

private noncomputable def adjust (z : cocycles₂ A) (b : G → A) : cocycles₂ A :=
  z - ⟨(d₁₂ A) b, d₁₂_apply_mem_cocycles₂ b⟩

private lemma adj_value (z : cocycles₂ A) (b : G → A) (x y : G) :
    curve A (adjust A z b) x y = curve A z x y - del A b x y :=
  rfl

private lemma adj_class (z : cocycles₂ A) (b : G → A) : H2π A z = H2π A (adjust A z b) := by
  apply (H2π_eq_iff ..).mpr; use b; funext p; change _ = z p - (z p - (d₁₂ A b) p)
  abel

private abbrev van :=
  ∀ b : H → A,
    (∀ s t : H, b (s * t) = A.ρ s.val (b t) + b s) →
      ∃ m : A, ∀ s : H, b s = A.ρ s.val m - m

private lemma rightAdjust (z : cocycles₂ A) (hh : ∀ h t : H, curve A z h.val t.val = 0) :
    ∃ b : G → A, ∀ x (h : H), curve A (adjust A z b) x h.val = 0 := by
  let f := curve A z
  have c := cc A z; have f00 : f 1 1 = 0 := hh 1 1
  have f1 (a : G) : f 1 a = 0 := by
    have e := c 1 1 a
    change f (1 * 1) a + f 1 1 = A.ρ 1 (f 1 a) + f 1 (1 * a) at e
    simpa [f00] using e.symm
  let s (a : G) := sec H (q H a)
  let r (a : G) := (s a)⁻¹ * a
  let b (a : G) := -f (s a) (r a)
  have sh (h : H) : s h = 1 := by
    change sec H (q H h.val) = 1
    rw [show q H h.val = 1 from (QuotientGroup.eq_one_iff _).mpr h.2, sec1]
  have bH (h : H) : b h = 0 := by dsimp only [b]; rw [sh, f1, neg_zero]
  have sx (x : G) (h : H) : s (x * h) = s x := by
    unfold s
    rw [map_mul, show q H h.val = 1 from (QuotientGroup.eq_one_iff _).mpr h.2, mul_one]
  refine ⟨b, fun x h => ?_⟩; rw [adj_value]
  change f x h.val - (A.ρ x (b h.val) - b (x * h) + b x) = 0; rw [bH, map_zero]
  dsimp only [b, r]; rw [sx]; have e := c (s x) ((s x)⁻¹ * x) h
  change f _ _ + f _ _ = A.ρ _ (f _ _) + f _ _ at e
  rw [mul_inv_cancel_left, show f ((s x)⁻¹ * x) h.val = 0 from hh ⟨_, rem_h H x⟩ h,
    map_zero, zero_add, mul_assoc] at e
  linear_combination (norm := abel) e

omit [H.Normal] in
private lemma rightDrop (z : cocycles₂ A) (rh : ∀ x (h : H), curve A z x h.val = 0)
    (x y : G) (h : H) : curve A z x (y * h) = curve A z x y := by
  have e := cc A z x y h.val; simpa [rh, map_zero] using e.symm

private lemma leftDropSecond (z : cocycles₂ A) (rh : ∀ x (h : H), curve A z x h.val = 0)
    (x y : G) (h : H) : curve A z x (h * y) = curve A z x y := by
  have k : y⁻¹ * h.val * y ∈ H := Subgroup.Normal.conj_mem' inferInstance _ h.property _
  simpa [mul_assoc] using rightDrop A H z rh x y ⟨_, k⟩

private lemma bothAdjust (hv : van A H) (z : cocycles₂ A)
    (rh : ∀ x (h : H), curve A z x h.val = 0) :
    ∃ b : G → A,
      (∀ x (h : H), curve A (adjust A z b) x h.val = 0) ∧
        ∀ (h : H) x, curve A (adjust A z b) h.val x = 0 := by
  classical
  let f := curve A z
  have ct (g : G) (h t : H) : f (h * t : H).val g = A.ρ h.val (f t.val g) + f h.val g := by
    have e := cc A z h.val t.val g
    rw [rh, add_zero, leftDropSecond A H z rh _ g t] at e; exact e
  choose d hd using fun g => hv (fun h => f h.val g) (ct g)
  let b (g : G) := if q H g = 1 then 0 else d (sec H (q H g))
  have bH (h : H) : b h.val = 0 := by
    simp only [b, show q H h.val = 1 from (QuotientGroup.eq_one_iff _).mpr h.2, ite_true]
  have br (x : G) (h : H) : b (x * h) = b x := by
    simp only [b, map_mul, show q H h.val = 1 from (QuotientGroup.eq_one_iff _).mpr h.2,
      mul_one]
  have bl (x : G) (h : H) : b (h * x) = b x := by
    simp only [b, map_mul, show q H h.val = 1 from (QuotientGroup.eq_one_iff _).mpr h.2,
      one_mul]
  refine ⟨b, ?_, ?_⟩
  · intro x h; rw [adj_value, rh]; simp [del, bH, br]
  · intro h x; rw [adj_value]; dsimp only [del]; rw [bl, bH, add_zero]
    by_cases e : q H x = 1
    · have xh := (QuotientGroup.eq_one_iff _).mp e
      rw [rh h.val ⟨x, xh⟩, bH ⟨x, xh⟩, map_zero]; abel
    · have eq := hd (sec H (q H x)) h
      have same := rightDrop A H z rh h.val (sec H (q H x)) ⟨_, rem_h H x⟩
      rw [mul_inv_cancel_left] at same; change f _ _ = f _ _ at same
      change f _ _ - (_ - _) = 0
      rw [same, eq, show b x = d (sec H (q H x)) from by
      simp only [b, e, ite_false]]
      abel

private lemma sectionize (x : G) (p : G → A) (drop : ∀ y (h : H), p (y * h) = p y) :
    p (sec H (q H x)) = p x := by
  have h := drop (sec H (q H x)) ⟨_, rem_h H x⟩
  simpa only [mul_inv_cancel_left] using h.symm

private noncomputable abbrev down :=
  A.quotientToInvariants H

private noncomputable abbrev infC :=
  mapCocycles₂ (A := down A H) (B := A) (q H)
    (Rep.ofHom (A.ρ.quotientToInvariants_lift H))

private lemma descent (z : cocycles₂ A) (rh : ∀ x (h : H), curve A z x h.val = 0)
    (lh : ∀ (h : H) x, curve A z h.val x = 0) :
    ∃ y : cocycles₂ (down A H), infC A H y = z := by
  let f := curve A z
  have d1 (x y : G) (h : H) : f (x * h.val) y = f x y := by
    have e := cc A z x h.val y
    rw [rh, lh, map_zero, zero_add, add_zero, leftDropSecond A H z rh _ _ h] at e; exact e
  have fx (x y : G) (h : H) : A.ρ h.val (f x y) = f x y := by
    have e := cc A z h.val x y; rw [lh, lh, add_zero, add_zero] at e
    change f (h.val * x) y = _ at e
    have k : x⁻¹ * h.val * x ∈ H := Subgroup.Normal.conj_mem' inferInstance _ h.2 _
    exact e.symm.trans (by simpa [mul_assoc] using d1 x y ⟨_, k⟩)
  let val (i j : G ⧸ H) : down A H := ⟨f (sec H i) (sec H j), fx (sec H i) (sec H j)⟩
  have ev (x y : G) : (val (q H x) (q H y)).val = f x y := by
    have p := sectionize A H x (fun u => f u (sec H (q H y))) (fun u h => d1 _ _ h)
    exact p.trans (sectionize A H y (fun u => f x u) (rightDrop A H z rh x))
  have co : (fun p : (G ⧸ H) × (G ⧸ H) => val p.1 p.2) ∈ cocycles₂ (down A H) := by
    apply (mem_cocycles₂_iff _).mpr; intro i j k
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H i
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H j
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective H k
    apply Subtype.ext
    change
      (val (q H x * q H y) (q H w)).val + (val (q H x) (q H y)).val =
        A.ρ x (val (q H y) (q H w)).val + (val (q H x) (q H y * q H w)).val
    rw [← map_mul, ← map_mul, ev, ev, ev, ev]; exact cc A z ..
  exact ⟨⟨_, co⟩, Subtype.ext (funext (fun p => ev p.1 p.2))⟩

private noncomputable abbrev resC :=
  mapCocycles₂ H.subtype (𝟙 (res H.subtype A))

private lemma liftClass (hv : van A H) (z : cocycles₂ A) (hz : H2π _ (resC A H z) = 0) :
    ∃ y : cocycles₂ (down A H), H2π A (infC A H y) = H2π A z := by
  classical
  obtain ⟨b, hb⟩ := (H2π_eq_zero_iff _).mp hz
  let c (x : G) : A := if t : x ∈ H then b ⟨x, t⟩ else 0
  have ch (x : H) : c x.val = b x := by simp [c, x.2]
  have zh (s t : H) : curve A (adjust A z c) s.val t.val = 0 := by
    rw [adj_value, del, ch, ch, show c (s.val * t.val) = b (s * t) from ch (s * t)]
    exact sub_eq_zero.mpr (congrFun hb (s, t)).symm
  obtain ⟨b₁, h₁⟩ := rightAdjust A H _ zh; obtain ⟨b₂, hr, hl⟩ := bothAdjust A H hv _ h₁
  obtain ⟨y, hy⟩ := descent A H _ hr hl
  exact ⟨y, by rw [hy, ← adj_class, ← adj_class, ← adj_class]⟩

private lemma injectNorm (hv : van A H) (z : cocycles₂ (down A H)) (zn : z (1, 1) = 0)
    (b : G → A) (hb : ∀ x y, del A b x y = (z (q H x, q H y)).val) : H2π _ z = 0 := by
  have zh (x : G ⧸ H) : z (x, 1) = 0 := by rw [cocycles₂_map_one_snd, zn, map_zero]
  have hz (x : G ⧸ H) : z (1, x) = 0 := by rw [cocycles₂_map_one_fst, zn]
  have qh (h : H) : q H h.val = 1 := (QuotientGroup.eq_one_iff _).mpr h.2
  have cr (s t : H) : b (s * t : H).val = A.ρ s.val (b t.val) + b s.val := by
    have e := hb s.val t.val; rw [qh, qh, zn] at e; dsimp only [del] at e
    change _ = 0 at e; change b (s.val * t.val) = _
    exact sub_eq_zero.mp (by linear_combination (norm := abel) -e)
  obtain ⟨w, hw⟩ := hv (fun h => b h.val) cr
  let a (g : G) := b g - (A.ρ g w - w)
  have ah (s : H) : a s.val = 0 := sub_eq_zero.mpr (hw s)
  have da (x y : G) : del A a x y = del A b x y := by
    dsimp only [a, del]
    rw [map_sub, map_sub, map_mul, mul_apply_eq_comp]; abel
  have r (g : G) (h : H) : a (g * h.val) = a g := by
    have e := (da g h.val).trans (hb ..)
    rw [qh, zh] at e; dsimp only [del] at e; rw [ah, map_zero] at e; change _ = 0 at e
    exact sub_eq_zero.mp (by linear_combination (norm := abel) -e)
  have fix (g : G) (h : H) : A.ρ h.val (a g) = a g := by
    have e := (da h.val g).trans (hb ..); rw [qh, hz] at e; dsimp only [del] at e
    rw [ah, add_zero] at e; change _ = 0 at e
    have k : g⁻¹ * h.val * g ∈ H := Subgroup.Normal.conj_mem' inferInstance _ h.2 _
    exact (sub_eq_zero.mp e).trans (by simpa [mul_assoc] using r g ⟨_, k⟩)
  let c (i : G ⧸ H) : down A H := ⟨a (sec H i), fix _⟩
  have cv (x : G) : (c (q H x)).val = a x := sectionize A H x a r
  apply (H2π_eq_zero_iff _).mpr; refine ⟨c, ?_⟩; funext p; obtain ⟨i, j⟩ := p
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H i
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H j; apply Subtype.ext
  change A.ρ x (c (q H y)).val - (c (q H x * q H y)).val + (c (q H x)).val = _
  rw [← map_mul, cv, cv, cv]; exact (da x y).trans (hb ..)

private lemma exactSeq (hv : van A H) :
    Function.Injective (HInfRes A H 2).f ∧ (HInfRes A H 2).Exact := by
  constructor
  · rw [injective_iff_map_eq_zero]; intro x hx
    induction x using H2_induction_on with
    | h z => ?_
    let b : G ⧸ H → down A H := fun _ => z (1, 1)
    let z' := adjust (down A H) z b
    have cz : H2π _ z = H2π _ z' := adj_class ..
    have norm : z' (1, 1) = 0 := by
      change z (1, 1) - ((down A H).ρ 1 (b 1) - b (1 * 1) + b 1) = 0; dsimp only [b]
      rw [map_one]; change z (1, 1) - (z (1, 1) - z (1, 1) + z (1, 1)) = 0; abel
    rw [cz] at hx ⊢; change map _ _ 2 (H2π _ z') = 0 at hx; rw [H2π_comp_map_apply] at hx
    obtain ⟨w, hw⟩ := (H2π_eq_zero_iff _).mp hx
    exact injectNorm A H hv z' norm w (fun u v => congrFun hw (u, v))
  · rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]; intro x hx
    induction x using H2_induction_on with
    | h z => ?_
    change map _ _ 2 (H2π _ z) = 0 at hx; rw [H2π_comp_map_apply] at hx
    obtain ⟨y, hy⟩ := liftClass A H hv z hx
    exact ⟨H2π _ y, by change map _ _ 2 (H2π _ y) = _; rw [H2π_comp_map_apply]; exact hy⟩

private noncomputable abbrev gRep {K L : Type} [Field K] [Field L] [Algebra K L] :=
  Rep.ofMulDistribMulAction (Gal(L/K)) Lˣ

private lemma unitVan {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (E : IntermediateField K L) [IsGalois K E] :
    van (gRep (K := K) (L := L)) E.fixingSubgroup := by
  intro b hb; let e := E.fixingSubgroupEquiv
  let c (g : Gal(L/E)) : Lˣ := (b (e.symm g)).toMul
  have cc : IsMulCocycle₁ c := by intro g h; dsimp only [c]; rw [map_mul, hb]; rfl
  obtain ⟨w, hw⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units c cc
  refine ⟨Additive.ofMul w, fun s => ?_⟩; have h := hw (e s); change _ = c _ at h
  dsimp only [c] at h; rw [e.symm_apply_apply] at h; exact congrArg Additive.ofMul h.symm

/-- **Degree-two inflation and restriction are exact for a finite Galois tower.**
Let L/K be finite Galois and E/K a Galois intermediate field. Write H for the automorphisms
fixing E. Inflation on degree-two field-unit cohomology is injective, and its image is
exactly the kernel of restriction to H. The quotient automorphism group and the fixed units
in the inflation source identify with the automorphisms of E/K and the units of E.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, II, Example 1.36, p. 72, applying Hilbert's Theorem 90.
-/
public theorem galois_tower_degree_two_inflation_restriction_descent {K L : Type}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (E : IntermediateField K L) [IsGalois K E] :
    let H := E.fixingSubgroup
    let A := Rep.ofMulDistribMulAction (Gal(L/K)) Lˣ
    let S := HInfRes A H 2
    Function.Injective S.f ∧
      S.Exact ∧
        Nonempty ((Gal(L/K) ⧸ H) ≃* Gal(E/K)) ∧
          ∀ u : Lˣ,
            (∀ s : H, Units.map s.val.toMonoidHom u = u) ↔
              ∃ v : Eˣ, Units.map (algebraMap E L).toMonoidHom v = u := by
  intro H A S; obtain ⟨inj, ex⟩ := exactSeq A H (unitVan E); refine ⟨inj, ex, ?_, ?_⟩
  · let r : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
    have hk : r.ker = H := E.restrictNormalHom_ker
    exact
      ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective _
            (AlgEquiv.restrictNormalHom_surjective L))⟩
  · intro u; constructor
    · intro h
      have m : u.val ∈ IntermediateField.fixedField H := fun s => congrArg Units.val (h s)
      change u.val ∈ IntermediateField.fixedField E.fixingSubgroup at m
      rw [IsGalois.fixedField_fixingSubgroup] at m
      have nz : (⟨u.val, m⟩ : E) ≠ 0 := fun z => u.ne_zero (congrArg Subtype.val z)
      exact ⟨Units.mk0 _ nz, Units.ext rfl⟩
    · rintro ⟨v, rfl⟩ s; apply Units.ext
      exact (IntermediateField.mem_fixingSubgroup_iff ..).mp s.2 v.val v.val.2


end groupCohomology
