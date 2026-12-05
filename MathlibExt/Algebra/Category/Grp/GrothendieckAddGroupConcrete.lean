/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.Grp.GrothendieckAddGroup

/-!
# Calculations in Grothendieck additive groups

Every element of the Grothendieck group of an additive commutative monoid is
a difference of canonical generators. Two such generators agree exactly when
adding a common monoid element makes their representatives equal. The
canonical generator map is injective exactly when the monoid is cancellative.

A monoid map `f:M→N` is cofinal when every `n:N` admits `n':N` and
`m:M` with `f m=n+n'`. An injective cofinal map induces an injective
completion map. Group completion also preserves binary products, with explicit coordinate maps and
an inverse. These constructions allow arbitrary monoids and independent
universes; cancellation is required only in its stated characterization.


Write `Groth(M)=GrothendieckAddGroup M` and `of:M→+Groth(M)` for the
canonical generator map.

## References

C. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Function

universe u v uM uN

namespace Algebra.GrothendieckAddGroup

/-- **Injectivity for a cofinal map.** Let `f:M→+N` be injective and cofinal: for every `n:N`, there
are `n':N` and `m:M` with `f m=n+n'`. Then `GrothendieckAddGroup.map f` is injective.
-/
theorem map_injective_of_cofinal
    {M : Type uM} {N : Type uN} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (hf : Function.Injective f)
    (hcofinal : ∀ n : N, ∃ n' : N, ∃ m : M, f m = n + n') :
    Function.Injective (map f) := by
  intro z w hzw
  obtain ⟨a, b, d, hz, hw⟩ :=
    (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj₂ z w
  have hza := congrArg (map f) hz
  have hwb := congrArg (map f) hw
  simp only [map_add, map_addMonoidOf] at hza hwb
  rw [hzw] at hza
  have hab : (AddLocalization.addMonoidOf (⊤ : AddSubmonoid N)) (f a) =
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid N)) (f b) :=
    hza.symm.trans hwb
  obtain ⟨c, hc⟩ :=
    (AddLocalization.addMonoidOf (⊤ : AddSubmonoid N)).eq_iff_exists.mp hab
  obtain ⟨c', m, hm⟩ := hcofinal c
  have hmab : f (m + a) = f (m + b) := by
    rw [map_add, map_add, hm]
    calc
      ((c : N) + c') + f a = c' + ((c : N) + f a) := by ac_rfl
      _ = c' + ((c : N) + f b) := by rw [hc]
      _ = ((c : N) + c') + f b := by ac_rfl
  have hma := hf hmab
  have hab' : (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)) a =
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)) b :=
    (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).eq_iff_exists.mpr
      ⟨⟨m, AddSubmonoid.mem_top _⟩, hma⟩
  exact add_right_cancel (hz.trans (hab'.trans hw.symm))


variable {M : Type u} [AddCommMonoid M]

/-- **Difference of generators.** For every `x:Groth(M)`, there exist `a,b:M` with `x=of a-of b`.

-/
theorem exists_eq_of_sub_of (x : GrothendieckAddGroup M) :
    ∃ a b : M, x = GrothendieckAddGroup.of a - GrothendieckAddGroup.of b := by
  let f := AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)
  let s := f.sec x
  refine ⟨s.1, s.2, ?_⟩
  apply (eq_sub_iff_add_eq).2
  change x + f s.2 = f s.1
  exact f.sec_spec x

/-- **Equality of generators.** `of a=of b` if and only if there exists `c:M` such that `a+c=b+c`.

-/
theorem of_eq_of_iff (a b : M) :
    GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔
      ∃ c : M, a + c = b + c := by
  let f := AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)
  change f.toAddMonoidHom a = f.toAddMonoidHom b ↔ _
  constructor
  · intro hab
    have hab' : f a = f b := hab
    obtain ⟨c, hc⟩ := (AddSubmonoid.LocalizationMap.eq_iff_exists f).mp hab'
    exact ⟨c, by simpa [add_comm] using hc⟩
  · rintro ⟨c, hc⟩
    have hfc : f a = f b :=
      (AddSubmonoid.LocalizationMap.eq_iff_exists f).2
        ⟨⟨c, AddSubmonoid.mem_top c⟩, by simpa [add_comm] using hc⟩
    exact hfc

/-- **Cancellation criterion.** The map `of:M→+Groth(M)` is injective if and only if `M` satisfies
additive cancellation.
-/
theorem of_injective_iff_isCancelAdd :
    Function.Injective (GrothendieckAddGroup.of : M →+ GrothendieckAddGroup M) ↔
      IsCancelAdd M := by
  constructor
  · intro hinj
    let hright : IsRightCancelAdd M :=
      ⟨fun c a b hab ↦ hinj ((of_eq_of_iff a b).2 ⟨c, hab⟩)⟩
    exact @AddCommMagma.IsRightCancelAdd.toIsCancelAdd M _ hright
  · intro h
    exact @GrothendieckAddGroup.of_injective M _ h

/-- **Zero induced map.** `map(0:M→+N)=0:Groth(M)→+Groth(N)`. -/
@[simp]
theorem map_zero {N : Type v} [AddCommMonoid N] :
    map (0 : M →+ N) = (0 : GrothendieckAddGroup M →+ GrothendieckAddGroup N) := by
  apply hom_ext
  ext x
  simp only [AddMonoidHom.comp_apply, map_of, AddMonoidHom.zero_apply]
  exact _root_.map_zero GrothendieckAddGroup.of

section Product

variable {N : Type v} [AddCommMonoid N]

/-- **Group completion of a product.** The additive map `Groth(M×N)→+Groth(M)×Groth(N)` is the pair
of maps induced by the coordinate projections; it sends `of(m,n)` to `(of m,of n)`.
-/
noncomputable def prodMap :
    GrothendieckAddGroup (M × N) →+
      GrothendieckAddGroup M × GrothendieckAddGroup N :=
  (map (AddMonoidHom.fst M N)).prod (map (AddMonoidHom.snd M N))

/-- **Inverse product map.** For `x:Groth(M)` and `y:Groth(N)`, `prodMapInv(x,y)=map(inl) x+map(inr)
y`, where `inl(m)=(m,0)` and `inr(n)=(0,n)`.
-/
noncomputable def prodMapInv :
    GrothendieckAddGroup M × GrothendieckAddGroup N →+
      GrothendieckAddGroup (M × N) where
  toFun x :=
    map (AddMonoidHom.inl M N) x.1 + map (AddMonoidHom.inr M N) x.2
  map_zero' := by simp
  map_add' x y := by
    change
      map (AddMonoidHom.inl M N) (x.1 + y.1) +
          map (AddMonoidHom.inr M N) (x.2 + y.2) = _
    rw [map_add, map_add]
    ac_rfl

/-- **Product map on a generator.** `prodMap(of(m,n))=(of m,of n)`. -/
theorem prodMap_of (m : M) (n : N) :
    prodMap (M := M) (N := N) (GrothendieckAddGroup.of (m, n)) =
      (GrothendieckAddGroup.of m, GrothendieckAddGroup.of n) := by
  apply Prod.ext
  · change map (AddMonoidHom.fst M N) (GrothendieckAddGroup.of (m, n)) = _
    rw [map_of]
    rfl
  · change map (AddMonoidHom.snd M N) (GrothendieckAddGroup.of (m, n)) = _
    rw [map_of]
    rfl

/-- **Inverse product map on generators.** `prodMapInv(of m,of n)=of(m,n)`. -/
theorem prodMapInv_of_of (m : M) (n : N) :
    prodMapInv (M := M) (N := N)
        (GrothendieckAddGroup.of m, GrothendieckAddGroup.of n) =
      GrothendieckAddGroup.of (m, n) := by
  unfold prodMapInv
  change
    map (AddMonoidHom.inl M N) (GrothendieckAddGroup.of m) +
        map (AddMonoidHom.inr M N) (GrothendieckAddGroup.of n) =
      GrothendieckAddGroup.of (m, n)
  rw [map_of, map_of]
  change
    GrothendieckAddGroup.of (m, 0) + GrothendieckAddGroup.of (0, n) =
      GrothendieckAddGroup.of (m, n)
  simpa using
    (map_add (GrothendieckAddGroup.of : M × N →+ GrothendieckAddGroup (M × N))
      (m, 0) (0, n)).symm

private theorem map_fst_inl (x : GrothendieckAddGroup M) :
    map (AddMonoidHom.fst M N) (map (AddMonoidHom.inl M N) x) = x := by
  have h := map_comp (AddMonoidHom.inl M N) (AddMonoidHom.fst M N)
  rw [AddMonoidHom.fst_comp_inl, map_id] at h
  exact (DFunLike.congr_fun h x).symm

private theorem map_fst_inr (x : GrothendieckAddGroup N) :
    map (AddMonoidHom.fst M N) (map (AddMonoidHom.inr M N) x) = 0 := by
  have h := map_comp (AddMonoidHom.inr M N) (AddMonoidHom.fst M N)
  rw [AddMonoidHom.fst_comp_inr, map_zero] at h
  exact (DFunLike.congr_fun h x).symm

private theorem map_snd_inl (x : GrothendieckAddGroup M) :
    map (AddMonoidHom.snd M N) (map (AddMonoidHom.inl M N) x) = 0 := by
  have h := map_comp (AddMonoidHom.inl M N) (AddMonoidHom.snd M N)
  rw [AddMonoidHom.snd_comp_inl, map_zero] at h
  exact (DFunLike.congr_fun h x).symm

private theorem map_snd_inr (x : GrothendieckAddGroup N) :
    map (AddMonoidHom.snd M N) (map (AddMonoidHom.inr M N) x) = x := by
  have h := map_comp (AddMonoidHom.inr M N) (AddMonoidHom.snd M N)
  rw [AddMonoidHom.snd_comp_inr, map_id] at h
  exact (DFunLike.congr_fun h x).symm

/-- **Left inverse of the product map.** For every `x:Groth(M×N)`, `prodMapInv(prodMap x)=x`. -/
@[simp]
theorem prodMapInv_prodMap (x : GrothendieckAddGroup (M × N)) :
    prodMapInv (M := M) (N := N) (prodMap (M := M) (N := N) x) = x := by
  have h :
      (prodMapInv (M := M) (N := N)).comp (prodMap (M := M) (N := N)) =
        AddMonoidHom.id (GrothendieckAddGroup (M × N)) := by
    apply hom_ext
    ext mn
    rcases mn with ⟨m, n⟩
    simp only [AddMonoidHom.comp_apply, prodMap_of, prodMapInv_of_of,
      AddMonoidHom.id_apply]
  exact DFunLike.congr_fun h x

/-- **Right inverse of the product map.** For every `x:Groth(M)×Groth(N)`, `prodMap(prodMapInv
x)=x`.
-/
@[simp]
theorem prodMap_prodMapInv
    (x : GrothendieckAddGroup M × GrothendieckAddGroup N) :
    prodMap (M := M) (N := N) (prodMapInv (M := M) (N := N) x) = x := by
  rcases x with ⟨x, y⟩
  apply Prod.ext
  · change
      map (AddMonoidHom.fst M N)
          (map (AddMonoidHom.inl M N) x + map (AddMonoidHom.inr M N) y) = x
    rw [map_add, map_fst_inl, map_fst_inr, add_zero]
  · change
      map (AddMonoidHom.snd M N)
          (map (AddMonoidHom.inl M N) x + map (AddMonoidHom.inr M N) y) = y
    rw [map_add, map_snd_inl, map_snd_inr, zero_add]

/-- **Product equivalence for group completion.** The additive equivalence
`Groth(M×N)≃+Groth(M)×Groth(N)` has forward map `prodMap` and inverse `prodMapInv`.
-/
noncomputable def prodEquiv :
    GrothendieckAddGroup (M × N) ≃+
      GrothendieckAddGroup M × GrothendieckAddGroup N where
  toFun := prodMap (M := M) (N := N)
  invFun := prodMapInv (M := M) (N := N)
  left_inv := prodMapInv_prodMap
  right_inv := prodMap_prodMapInv
  map_add' := map_add (prodMap (M := M) (N := N))

/-- **Product equivalence on a generator.** `prodEquiv(of(m,n))=(of m,of n)`. -/
theorem prodEquiv_of (m : M) (n : N) :
    prodEquiv (M := M) (N := N) (GrothendieckAddGroup.of (m, n)) =
      (GrothendieckAddGroup.of m, GrothendieckAddGroup.of n) :=
  prodMap_of m n

/-- **Inverse product equivalence on generators.** `prodEquiv.symm(of m,of n)=of(m,n)`. -/
theorem prodEquiv_symm_of_of (m : M) (n : N) :
    (prodEquiv (M := M) (N := N)).symm
        (GrothendieckAddGroup.of m, GrothendieckAddGroup.of n) =
      GrothendieckAddGroup.of (m, n) :=
  prodMapInv_of_of m n

/-- **Product map on a localization generator.** `prodMap(AddLocalization.addMonoidOf ⊤ (m,n))=(of
m,of n)`.
-/
@[simp]
theorem prodMap_addMonoidOf (m : M) (n : N) :
    prodMap (M := M) (N := N)
        ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid (M × N))) (m, n)) =
      (GrothendieckAddGroup.of m, GrothendieckAddGroup.of n) :=
  prodMap_of m n

/-- **Inverse product map on localization generators.** `prodMapInv(AddLocalization.addMonoidOf ⊤
m,AddLocalization.addMonoidOf ⊤ n)=of(m,n)`.
-/
@[simp]
theorem prodMapInv_addMonoidOf_addMonoidOf (m : M) (n : N) :
    prodMapInv (M := M) (N := N)
        ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)) m,
          (AddLocalization.addMonoidOf (⊤ : AddSubmonoid N)) n) =
      GrothendieckAddGroup.of (m, n) :=
  prodMapInv_of_of m n

/-- **Product equivalence on a localization generator.** `prodEquiv(AddLocalization.addMonoidOf ⊤
(m,n))=(of m,of n)`.
-/
@[simp]
theorem prodEquiv_addMonoidOf (m : M) (n : N) :
    prodEquiv (M := M) (N := N)
        ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid (M × N))) (m, n)) =
      (GrothendieckAddGroup.of m, GrothendieckAddGroup.of n) :=
  prodEquiv_of m n

/-- **Inverse product equivalence on localization generators.**
`prodEquiv.symm(AddLocalization.addMonoidOf ⊤ m,AddLocalization.addMonoidOf ⊤ n)=of(m,n)`.
-/
@[simp]
theorem prodEquiv_symm_addMonoidOf_addMonoidOf (m : M) (n : N) :
    (prodEquiv (M := M) (N := N)).symm
        ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)) m,
          (AddLocalization.addMonoidOf (⊤ : AddSubmonoid N)) n) =
      GrothendieckAddGroup.of (m, n) :=
  prodEquiv_symm_of_of m n

end Product

end Algebra.GrothendieckAddGroup

end
