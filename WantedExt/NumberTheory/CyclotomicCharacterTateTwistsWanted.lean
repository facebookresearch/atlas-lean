/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import MathlibExt.NumberTheory.NumberField.Cyclotomic.Unramified

/-!
# Cyclotomic character and Tate twists
-/

open scoped NumberField TensorProduct
open CategoryTheory CategoryTheory.Limits Topology IsDedekindDomain

universe u v w

noncomputable section

namespace Field

private abbrev CyclotomicPrimes (k : Type u) [Field k] :=
  {p : Nat.Primes // (p : ℕ) ≠ ringChar k}

private instance cyclotomicPrimeFact {k : Type u} [Field k] (p : CyclotomicPrimes k) :
    Fact (Nat.Prime (p.val : ℕ)) := ⟨p.val.property⟩

private abbrev CyclotomicUnits (k : Type u) [Field k] :=
  (p : CyclotomicPrimes k) → ℤ_[(p.val : ℕ)]ˣ

private def PrimeToChar (k : Type u) [Field k] (n : ℕ) : Prop :=
  ringChar k = 0 ∨ Nat.Coprime n (ringChar k)

private abbrev FiniteCharacters (k : Type u) [Field k] :=
  (n : ℕ) → 0 < n → PrimeToChar k n → absoluteGaloisGroup k →* (ZMod n)ˣ

private def Congruent (k : Type u) [Field k] (n : ℕ) (a : ℤ)
    (α : CyclotomicUnits k) : Prop :=
  ∀ p : CyclotomicPrimes k,
    (a : ZMod ((p.val : ℕ) ^ n.factorization (p.val : ℕ))) =
      PadicInt.toZModPow (n.factorization (p.val : ℕ)) (α p : ℤ_[(p.val : ℕ)])

private def CharacterSpec (k : Type u) [Field k]
    (χ : absoluteGaloisGroup k →* CyclotomicUnits k) : Prop :=
  ∀ (n : ℕ), 0 < n → PrimeToChar k n → ∀ σ : absoluteGaloisGroup k,
    (∃ a : ℤ, Congruent k n a (χ σ)) ∧
    ∀ (a : ℤ), Congruent k n a (χ σ) →
      ∀ ζ : (AlgebraicClosure k)ˣ, ζ ^ n = 1 →
        (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ)
          (ζ : AlgebraicClosure k) = (ζ ^ a : (AlgebraicClosure k)ˣ)

private def actionContinuous (G : Type*) [TopologicalSpace G]
    (R : Type*) [Semiring R] (A : Type*) [AddCommMonoid A] [Module R A]
    [Monoid G] [TopologicalSpace A] (ρ : Representation R G A) : Prop :=
  Continuous (fun x : G × A => ρ x.1 x.2)

private def finiteTwists (k : Type u) [Field k] (χn : FiniteCharacters k) : Prop :=
  ∀ (A : Type v) [AddCommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (hc : PrimeToChar k (Nat.card A)),
    ∃ twist : Representation ℤ (absoluteGaloisGroup k) A → ℤ →
        Representation ℤ (absoluteGaloisGroup k) A,
      ∀ (ρ : Representation ℤ (absoluteGaloisGroup k) A) (i : ℤ),
        (∀ σ a, twist ρ i σ a =
          ((χn (Nat.card A) Nat.card_pos hc σ ^ i : (ZMod (Nat.card A))ˣ) :
            ZMod (Nat.card A)).val • ρ σ a) ∧
        (actionContinuous _ ℤ A ρ → actionContinuous _ ℤ A (twist ρ i)) ∧
        twist ρ 0 = ρ ∧ ∀ j : ℤ, twist (twist ρ i) j = twist ρ (i + j)

private def limitTwists (k : Type u) [Field k] (χn : FiniteCharacters k) : Prop :=
  (∀ (J : Type w) [SmallCategory J] [IsFiltered J]
    (F : J ⥤ ModuleCat.{v} ℤ) (hfin : ∀ j, Finite (F.obj j))
    (hc : ∀ j, PrimeToChar k (Nat.card (F.obj j)))
    (ρ : ∀ j, Representation ℤ (absoluteGaloisGroup k) (F.obj j)),
    letI (j : J) : Finite (F.obj j) := hfin j
    letI (j : J) : TopologicalSpace (F.obj j) := ⊥
    (∀ j, actionContinuous _ ℤ (F.obj j) (ρ j)) →
    (∀ {j j'} (f : j ⟶ j') σ x, F.map f (ρ j σ x) = ρ j' σ (F.map f x)) →
    ∀ (c : Cocone F) (_ : IsColimit c) [TopologicalSpace c.pt] [DiscreteTopology c.pt],
    ∃ (τ : ∀ j, ℤ → Representation ℤ (absoluteGaloisGroup k) (F.obj j))
      (τL : ℤ → Representation ℤ (absoluteGaloisGroup k) c.pt),
      (∀ j i σ a, τ j i σ a =
        ((χn (Nat.card (F.obj j)) Nat.card_pos (hc j) σ ^ i :
          (ZMod (Nat.card (F.obj j)))ˣ) : ZMod (Nat.card (F.obj j))).val • ρ j σ a) ∧
      (∀ i, actionContinuous _ ℤ c.pt (τL i)) ∧
      ∀ j i σ a, τL i σ (c.ι.app j a) = c.ι.app j (τ j i σ a)) ∧
  (∀ (J : Type w) [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ ModuleCat.{v} ℤ) (hfin : ∀ j, Finite (F.obj j))
    (hc : ∀ j, PrimeToChar k (Nat.card (F.obj j)))
    (ρ : ∀ j, Representation ℤ (absoluteGaloisGroup k) (F.obj j)),
    letI (j : J) : Finite (F.obj j) := hfin j
    letI (j : J) : TopologicalSpace (F.obj j) := ⊥
    (∀ j, actionContinuous _ ℤ (F.obj j) (ρ j)) →
    (∀ {j j'} (f : j ⟶ j') σ x, F.map f (ρ j σ x) = ρ j' σ (F.map f x)) →
    ∀ (c : Cone F) (_ : IsLimit c) [TopologicalSpace c.pt],
    IsInducing (fun x : c.pt => fun j => c.π.app j x) →
    ∃ (τ : ∀ j, ℤ → Representation ℤ (absoluteGaloisGroup k) (F.obj j))
      (τL : ℤ → Representation ℤ (absoluteGaloisGroup k) c.pt),
      (∀ j i σ a, τ j i σ a =
        ((χn (Nat.card (F.obj j)) Nat.card_pos (hc j) σ ^ i :
          (ZMod (Nat.card (F.obj j)))ˣ) : ZMod (Nat.card (F.obj j))).val • ρ j σ a) ∧
      (∀ i, actionContinuous _ ℤ c.pt (τL i)) ∧
      ∀ j i σ a, c.π.app j (τL i σ a) = τ j i σ (c.π.app j a))

private abbrev QZ (p : ℕ) [Fact p.Prime] :=
  ℚ_[p] ⧸ LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

private abbrev Mu (k : Type u) [Field k] (n : ℕ) :=
  Additive (rootsOfUnity n (AlgebraicClosure k))

private def muUnit {k : Type u} [Field k] {n : ℕ} (x : Mu k n) :
    (AlgebraicClosure k)ˣ := (Additive.toMul x).val

private def ellCharacter (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] :
    absoluteGaloisGroup k →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure k) p).comp
    { toFun := fun σ => (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ).toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

private def scalarModels (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] : Prop :=
  let χ := ellCharacter k p
  letI : TopologicalSpace (QZ p) := ⊥
  ∃ (ρZ : ℤ → Representation ℤ_[p] (absoluteGaloisGroup k) ℤ_[p])
    (ρQZ : ℤ → Representation ℤ_[p] (absoluteGaloisGroup k) (QZ p))
    (f : ∀ m n : ℕ, m ≤ n → ZMod (p ^ m) →+ ZMod (p ^ n))
    (ρD : ℤ → Representation ℤ (absoluteGaloisGroup k)
      (AddCommGroup.DirectLimit (fun m : ℕ => ZMod (p ^ m)) f))
    (eD : AddCommGroup.DirectLimit (fun m : ℕ => ZMod (p ^ m)) f ≃+ QZ p),
    letI : TopologicalSpace (AddCommGroup.DirectLimit (fun m : ℕ => ZMod (p ^ m)) f) := ⊥
    (∀ i σ a, ρZ i σ a = (χ σ ^ i : ℤ_[p]ˣ) • a) ∧
    (∀ i σ a, ρQZ i σ a = (χ σ ^ i : ℤ_[p]ˣ) • a) ∧
    (∀ i, actionContinuous _ ℤ_[p] ℤ_[p] (ρZ i) ∧
      actionContinuous _ ℤ_[p] (QZ p) (ρQZ i)) ∧
    (∀ m n h (a : ℤ), f m n h (a : ZMod (p ^ m)) =
      (p : ZMod (p ^ n)) ^ (n - m) * (a : ZMod (p ^ n))) ∧
    (∀ m n h (a : ℤ_[p]), ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m))
      (PadicInt.toZModPow n a) = PadicInt.toZModPow m a) ∧
    (∀ a : (m : ℕ) → ZMod (p ^ m),
      (∀ m n h, ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m)) (a n) = a m) →
      ∃! x : ℤ_[p], ∀ m, PadicInt.toZModPow m x = a m) ∧
    IsInducing (fun x : ℤ_[p] => fun m : ℕ => PadicInt.toZModPow m x) ∧
    (∀ i m σ a, PadicInt.toZModPow m (ρZ i σ a) =
      PadicInt.toZModPow m (χ σ ^ i : ℤ_[p]ˣ) * PadicInt.toZModPow m a) ∧
    (∀ m (a : ℤ), eD (AddCommGroup.DirectLimit.of _ f m (a : ZMod (p ^ m))) =
      Submodule.Quotient.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)) ∧
    (∀ i m σ a, ρD i σ (AddCommGroup.DirectLimit.of _ f m a) =
      AddCommGroup.DirectLimit.of _ f m
        (PadicInt.toZModPow m (χ σ ^ i : ℤ_[p]ˣ) * a)) ∧
    (∀ i, actionContinuous _ ℤ
      (AddCommGroup.DirectLimit (fun m : ℕ => ZMod (p ^ m)) f) (ρD i)) ∧
    Continuous eD ∧ Continuous eD.symm ∧
    ∀ i σ a, eD (ρD i σ a) = ρQZ i σ (eD a)

private abbrev RootSystem (k : Type u) [Field k] (p : ℕ) :=
  {ζ : ℕ → (AlgebraicClosure k)ˣ //
    (∀ m, IsPrimitiveRoot (ζ m : AlgebraicClosure k) (p ^ m)) ∧
      ∀ m, ζ (m + 1) ^ p = ζ m}

private def geometricModels (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] : Prop :=
  let χ := ellCharacter k p
  letI (m : ℕ) : TopologicalSpace (Mu k (p ^ m)) := ⊥
  letI : TopologicalSpace (QZ p) := ⊥
  Nonempty (RootSystem k p) ∧
  ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module ℤ_[p] T) (_ : TopologicalSpace T)
    (π : ∀ m : ℕ, T →+ Mu k (p ^ m))
    (ρT : Representation ℤ_[p] (absoluteGaloisGroup k) T)
    (ρμ : ∀ m : ℕ, Representation ℤ (absoluteGaloisGroup k) (Mu k (p ^ m)))
    (fμ : ∀ m n : ℕ, m ≤ n → Mu k (p ^ m) →+ Mu k (p ^ n))
    (ρD : Representation ℤ (absoluteGaloisGroup k)
      (AddCommGroup.DirectLimit (fun m : ℕ => Mu k (p ^ m)) fμ))
    (ρQZ : Representation ℤ_[p] (absoluteGaloisGroup k) (QZ p))
    (eFin : RootSystem k p → ∀ m : ℕ, ZMod (p ^ m) ≃+ Mu k (p ^ m))
    (eT : RootSystem k p → ℤ_[p] ≃ₗ[ℤ_[p]] T)
    (eD : RootSystem k p → QZ p ≃+ AddCommGroup.DirectLimit (fun m : ℕ => Mu k (p ^ m)) fμ),
    letI : TopologicalSpace
      (AddCommGroup.DirectLimit (fun m : ℕ => Mu k (p ^ m)) fμ) := ⊥
    (∀ m σ a, (muUnit (ρμ m σ a) : AlgebraicClosure k) =
      (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ)
        (muUnit a : AlgebraicClosure k)) ∧
    (∀ m n h a, (muUnit (fμ m n h a) : (AlgebraicClosure k)ˣ) =
      (muUnit a : (AlgebraicClosure k)ˣ)) ∧
    (∀ m x, (muUnit (π (m + 1) x) : (AlgebraicClosure k)ˣ) ^ p =
      (muUnit (π m x) : (AlgebraicClosure k)ˣ)) ∧
    (∀ a : (m : ℕ) → Mu k (p ^ m),
      (∀ m, (muUnit (a (m + 1)) : (AlgebraicClosure k)ˣ) ^ p =
        (muUnit (a m) : (AlgebraicClosure k)ˣ)) →
      ∃! x : T, ∀ m, π m x = a m) ∧
    IsInducing (fun x : T => fun m => π m x) ∧
    (∀ m σ x, π m (ρT σ x) = ρμ m σ (π m x)) ∧
    (∀ m σ x, ρD σ (AddCommGroup.DirectLimit.of _ fμ m x) =
      AddCommGroup.DirectLimit.of _ fμ m (ρμ m σ x)) ∧
    (∀ σ x, ρQZ σ x = (χ σ : ℤ_[p]ˣ) • x) ∧
    actionContinuous _ ℤ_[p] T ρT ∧ actionContinuous _ ℤ_[p] (QZ p) ρQZ ∧
    (∀ s m (a : ℤ), (muUnit (eFin s m (a : ZMod (p ^ m))) :
      (AlgebraicClosure k)ˣ) = s.val m ^ a) ∧
    (∀ s m σ a, eFin s m (PadicInt.toZModPow m (χ σ : ℤ_[p]ˣ) * a) =
      ρμ m σ (eFin s m a)) ∧
    (∀ s m n h a, (muUnit (eFin s n a) : (AlgebraicClosure k)ˣ) ^ p ^ (n - m) =
      (muUnit (eFin s m
        (ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m)) a)) : (AlgebraicClosure k)ˣ)) ∧
    (∀ s m n h a, fμ m n h (eFin s m a) =
      eFin s n ((p : ZMod (p ^ n)) ^ (n - m) * (a.val : ZMod (p ^ n)))) ∧
    (∀ s m x, π m (eT s x) = eFin s m (PadicInt.toZModPow m x)) ∧
    (∀ s, Continuous (eT s) ∧ Continuous (eT s).symm) ∧
    (∀ s σ x, ρT σ (eT s x) = eT s ((χ σ : ℤ_[p]ˣ) • x)) ∧
    (∀ s m (a : ℤ), eD s (Submodule.Quotient.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)) =
      AddCommGroup.DirectLimit.of _ fμ m (eFin s m (a : ZMod (p ^ m)))) ∧
    (∀ s σ x, ρD σ (eD s x) = eD s (ρQZ σ x)) ∧
    actionContinuous _ ℤ (AddCommGroup.DirectLimit (fun m : ℕ => Mu k (p ^ m)) fμ) ρD ∧
    (∀ s, Continuous (eD s) ∧ Continuous (eD s).symm) ∧
    (∀ s t, ∃ b : ℤ_[p]ˣ,
      (∀ m, t.val m = s.val m ^ (PadicInt.toZModPow m (b : ℤ_[p])).val) ∧
      (∀ m x, eFin t m x = eFin s m (PadicInt.toZModPow m (b : ℤ_[p]) * x)) ∧
      (∀ x, eT t x = eT s (b • x)) ∧ ∀ x, eD t x = eD s (b • x)) ∧
    ∃ (_ : Module ℚ_[p] (T ⊗[ℤ_[p]] ℚ_[p]))
      (_ : TopologicalSpace (T ⊗[ℤ_[p]] ℚ_[p]))
      (ρV : Representation ℚ_[p] (absoluteGaloisGroup k) (T ⊗[ℤ_[p]] ℚ_[p]))
      (eV : RootSystem k p → ℚ_[p] ≃ₗ[ℚ_[p]] (T ⊗[ℤ_[p]] ℚ_[p])),
      (∀ (q : ℚ_[p]) (x : T) (y : ℚ_[p]),
        q • (x ⊗ₜ[ℤ_[p]] y) = x ⊗ₜ[ℤ_[p]] (q * y)) ∧
      FiniteDimensional ℚ_[p] (T ⊗[ℤ_[p]] ℚ_[p]) ∧
      Module.finrank ℚ_[p] (T ⊗[ℤ_[p]] ℚ_[p]) = 1 ∧
      actionContinuous _ ℚ_[p] (T ⊗[ℤ_[p]] ℚ_[p]) ρV ∧
      (∀ σ x q, ρV σ (x ⊗ₜ[ℤ_[p]] q) = ρT σ x ⊗ₜ[ℤ_[p]] q) ∧
      (∀ s q, eV s q = eT s 1 ⊗ₜ[ℤ_[p]] q) ∧
      (∀ s, Continuous (eV s) ∧ Continuous (eV s).symm) ∧
      (∀ s σ q, ρV σ (eV s q) = eV s ((χ σ : ℤ_[p]ˣ) • q)) ∧
      ∀ s t (b : ℤ_[p]ˣ), (∀ x, eT t x = eT s (b • x)) →
        ∀ q, eV t q = eV s (b • q)

private def positiveTensorTwists (k : Type u) [Field k] (χn : FiniteCharacters k) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (hc : PrimeToChar k n) (i : ℕ), 0 < i →
    ∀ ζ : (AlgebraicClosure k)ˣ, IsPrimitiveRoot (ζ : AlgebraicClosure k) n →
    ∃ (ρμ : Representation ℤ (absoluteGaloisGroup k) (Mu k n))
      (ρT : Representation ℤ (absoluteGaloisGroup k) (TensorPower ℤ i (Mu k n)))
      (e : ZMod n ≃+ TensorPower ℤ i (Mu k n)) (z : Mu k n),
      (muUnit z : (AlgebraicClosure k)ˣ) = ζ ∧
      (∀ σ a, (muUnit (ρμ σ a) : AlgebraicClosure k) =
        (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ)
          (muUnit a : AlgebraicClosure k)) ∧
      (∀ σ a, ρT σ (PiTensorProduct.tprod ℤ a) =
        PiTensorProduct.tprod ℤ (fun j : Fin i => ρμ σ (a j))) ∧
      e 1 = PiTensorProduct.tprod ℤ (fun _ : Fin i => z) ∧
      ∀ σ a, e (((χn n hn hc σ ^ (i : ℤ) : (ZMod n)ˣ) : ZMod n) * a) = ρT σ (e a)

private def vectorTwists (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (ρ : Representation ℚ_[p] (absoluteGaloisGroup k) V),
    actionContinuous _ ℚ_[p] V ρ →
    ∃ (_ : TopologicalSpace (V ⊗[ℤ_[p]] ℤ_[p]))
      (τ : ℤ → Representation ℚ_[p] (absoluteGaloisGroup k) (V ⊗[ℤ_[p]] ℤ_[p]))
      (e : (V ⊗[ℤ_[p]] ℤ_[p]) ≃ₗ[ℚ_[p]] V)
      (dualTwist : Representation ℚ_[p] (absoluteGaloisGroup k) (Module.Dual ℚ_[p] V)),
      (∀ i σ v z, τ i σ (v ⊗ₜ[ℤ_[p]] z) =
        ρ σ v ⊗ₜ[ℤ_[p]] ((ellCharacter k p σ ^ i : ℤ_[p]ˣ) • z)) ∧
      (∀ v z, e (v ⊗ₜ[ℤ_[p]] z) = z • v) ∧
      Continuous e ∧ Continuous e.symm ∧
      (∀ i, actionContinuous _ ℚ_[p] (V ⊗[ℤ_[p]] ℤ_[p]) (τ i)) ∧
      (∀ i σ x, e (τ i σ x) = (ellCharacter k p σ ^ i : ℤ_[p]ˣ) • ρ σ (e x)) ∧
      ∀ σ f v, dualTwist σ f v =
        (ellCharacter k p σ : ℤ_[p]ˣ) • (Representation.dual ρ σ f v)

private def unramifiedExtension (F : Type u) [Field F] [NumberField F]
    (S : Set (NumberField.InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F))) :
    IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.fixedField
    (⨆ (v : HeightOneSpectrum (𝓞 F)) (_ : Sum.inr v ∉ S)
      (P : Ideal (𝓞 (AlgebraicClosure F))) (_ : P.IsMaximal)
      (_ : P.under (𝓞 F) = v.asIdeal),
        P.inertia (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

private def numberFieldTwists (k : Type u) [Field k] : Prop :=
  ∀ [NumberField k] (p : ℕ) [Fact p.Prime]
    (S : Set (NumberField.InfinitePlace k ⊕ HeightOneSpectrum (𝓞 k))),
    (∀ v : NumberField.InfinitePlace k, Sum.inl v ∈ S) →
    (∀ v : HeightOneSpectrum (𝓞 k), (p : 𝓞 k) ∈ v.asIdeal → Sum.inr v ∈ S) →
    let E := unramifiedExtension k S
    letI : TopologicalSpace (QZ p) := ⊥
    (∀ m : ℕ, ∀ ζ : AlgebraicClosure k, ζ ^ p ^ m = 1 → ζ ∈ E) ∧
    ∃ (_ : Normal k E) (χS : (E ≃ₐ[k] E) →* ℤ_[p]ˣ)
      (ρZS : ℤ → Representation ℤ_[p] (E ≃ₐ[k] E) ℤ_[p])
      (ρQZS : ℤ → Representation ℤ_[p] (E ≃ₐ[k] E) (QZ p)),
      Continuous χS ∧
      (∀ σ : absoluteGaloisGroup k,
        χS (AlgEquiv.restrictNormalHom E
          (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ)) = ellCharacter k p σ) ∧
      (∀ i σ a, ρZS i σ a = (χS σ ^ i : ℤ_[p]ˣ) • a) ∧
      (∀ i σ a, ρQZS i σ a = (χS σ ^ i : ℤ_[p]ˣ) • a) ∧
      ∀ i, actionContinuous _ ℤ_[p] ℤ_[p] (ρZS i) ∧
        actionContinuous _ ℤ_[p] (QZ p) (ρQZS i)

/-- **Cyclotomic character and Tate twists.** For a field `k`, the absolute Galois group
has a unique continuous character into the product of the prime-to-characteristic
p-adic unit groups, determined by its action on all roots of unity. Its components
are Mathlib's cyclotomic characters restricted to the absolute Galois group.
For a finite discrete abelian Galois module of order prime to the characteristic,
the `i`-th twist keeps its underlying group and multiplies the original action of
`σ` by $\chi(\sigma)^i$. The construction extends to filtered discrete colimits and
cofiltered limits.

The scalar integral and torsion models have the specified reduction and multiplication
transition maps. The geometric integral model uses power maps and the geometric torsion
model uses inclusions. Compatible primitive roots give equivariant finite-level and
limit identifications; changing the compatible roots changes the identifications by a
p-adic unit. Positive finite twists identify with tensor powers of roots of unity.
Rational twists are tensor twists, the twisted dual uses `Representation.dual`, and the
rational geometric Tate module is one-dimensional with cyclotomic action. Over a number
field, the character and scalar twists descend to the maximal extension unramified
outside a set containing the infinite places and the places above the chosen prime.

Conventions: the algebraic closure presents the absolute Galois group, which is unchanged
by restricting to the separable closure. `PrimeToChar` allows every positive order in
characteristic zero. `QZ` is the quotient by the image of the p-adic integers
(`PadicInt.subring`). `unramifiedExtension` is the fixed field of the subgroup generated
by all inertia groups outside the prescribed set of places. All geometric identifications
are chosen, including the rational one; no canonical scalar-to-geometric identification
is asserted.

Sources: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, second edition,
electronic edition version 2.3 (2020), Definition (7.3.6), the subsequent remarks on p. 398,
and Proposition (8.3.4); J. Bellaïche, *An introduction to the conjecture of Bloch and Kato*
(2009), §§2.1.2–2.1.3. -/
public theorem_wanted exists_cyclotomicCharacter_tateTwists (k : Type u) [Field k] :
  ∃ (χ : absoluteGaloisGroup k →* CyclotomicUnits k) (χn : FiniteCharacters k),
    Continuous χ ∧ CharacterSpec k χ ∧
    (∀ ψ : absoluteGaloisGroup k →* CyclotomicUnits k, CharacterSpec k ψ → ψ = χ) ∧
    (∀ n hn hc, Continuous (χn n hn hc)) ∧
    (∀ n hn hc σ a, Congruent k n a (χ σ) ↔ (a : ZMod n) = (χn n hn hc σ : ZMod n)) ∧
    finiteTwists.{u, v} k χn ∧ limitTwists.{u, v, w} k χn ∧
    positiveTensorTwists k χn ∧
    (∀ p : CyclotomicPrimes k,
      (∀ m : ℕ, HasEnoughRootsOfUnity (AlgebraicClosure k) ((p.val : ℕ) ^ m)) ∧
      (∀ σ, χ σ p = ellCharacter k (p.val : ℕ) σ) ∧
      Continuous (ellCharacter k (p.val : ℕ)) ∧
      (∀ (σ : absoluteGaloisGroup k) (m : ℕ) (ζ : AlgebraicClosure k),
        ζ ^ (p.val : ℕ) ^ m = 1 →
        (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ) ζ =
          ζ ^ (PadicInt.toZModPow m (ellCharacter k (p.val : ℕ) σ : ℤ_[(p.val : ℕ)])).val) ∧
      scalarModels k (p.val : ℕ) ∧ geometricModels k (p.val : ℕ) ∧
      vectorTwists.{u, v} k (p.val : ℕ)) ∧
    numberFieldTwists k

end Field
