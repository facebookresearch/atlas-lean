/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Four cubic fields over a single quadratic discriminant
-/

namespace FourCubicFields
open Polynomial Finset
private def coeff : Fin 4 → ℤ × ℤ × ℤ :=
  ![(-1, 7, 8), (-6, 4, -7), (-4, -2, -7), (-10, 0, -1)]

private def prime : Fin 4 → ℕ :=
  ![13, 17, 19, 29]

private instance instSplittingPrime (i : Fin 4) : Fact (prime i).Prime :=
  ⟨by fin_cases i <;> decide⟩

private instance instSplittingModulus (i : Fin 4) : NeZero (prime i) :=
  ⟨(instSplittingPrime i).out.ne_zero⟩

private noncomputable def poly (i : Fin 4) : ℤ[X] :=
  let (b, c, d) := coeff i
  X ^ 3 + C b * X ^ 2 + C c * X + C d

private def value (i j : Fin 4) (x : ZMod (prime j)) :=
  let (b, c, d) := coeff i
  x ^ 3 + (b : ZMod (prime j)) * x ^ 2 + c * x + d

private def count (i j : Fin 4) : ℕ :=
  ((univ : Finset (ZMod (prime j))).filter fun x => value i j x = 0).card

private lemma sigs : ∀ i j : Fin 4, count i j = if i = j then 3 else 0 := by
  decide +kernel

private lemma dis :
    ∀ i : Fin 4,
      let (b, c, d) := coeff i
      b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d = -4027 :=
  by decide +kernel

private lemma irr (i : Fin 4) : Irreducible ((poly i).map (algebraMap ℤ ℚ)) := by
  obtain ⟨b, c, d, hb⟩ : ∃ b c d, coeff i = (b, c, d) := ⟨_, _, _, rfl⟩
  have f : poly i = X ^ 3 + C b * X ^ 2 + C c * X + C d := by simp [poly, hb]
  have mon : (poly i).Monic := by rw [f]; monicity!
  apply mon.irreducible_iff_irreducible_map_fraction_map.mp
  let j : Fin 4 := i + 1; have neq : i ≠ j := by dsimp [j]; omega
  let a : ℤ →+* ZMod (prime j) := Int.castRingHom _
  apply Polynomial.Monic.irreducible_of_irreducible_map (φ := a) _ mon
  have fa : (poly i).map a = X ^ 3 + C (a b) * X ^ 2 + C (a c) * X + C (a d) := by
    simp [f]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have n : ((poly i).map a).natDegree = 3 := by rw [fa]; compute_degree!
    rw [n]; decide
  · intro x e; have z : value i j x = 0 := by simpa [IsRoot, fa, value, hb, a] using e
    have nz : 0 < count i j := Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, z⟩⟩
    simp [sigs, neq] at nz

private abbrev K :=
  ZMod 3

private abbrev V :=
  K × K

private def dot (a x : V) : K :=
  a.1 * x.1 + a.2 * x.2

private def hom (a : V) : V →+ K where
  toFun := dot a
  map_zero' := by simp [dot]
  map_add' x y := by simp [dot]; ring

private def kernel (a : V) : Finset V :=
  univ.filter fun x => dot a x = 0

private def kernels : Finset (Finset V) :=
  (univ.erase (0 : V)).image kernel

private abbrev genuine :=
  { s : Finset V //
    ∃ f : V →+ K, Function.Surjective f ∧ s = univ.filter fun x => f x = 0 }

private lemma coords (f : V →+ K) : ∃ a : V, ∀ x : V, f x = dot a x := by
  refine ⟨(f (1, 0), f (0, 1)), ?_⟩; intro ⟨x, y⟩
  have e : (x, y) = x.val • ((1, 0) : V) + y.val • ((0, 1) : V) := by
    ext <;> simp [nsmul_eq_mul]
  rw [e, map_add, map_nsmul, map_nsmul, ← e]; simp [dot, nsmul_eq_mul, mul_comm]

private lemma full (a : V) : Function.Surjective (hom a) ↔ a ≠ 0 := by
  constructor
  · intro h e; obtain ⟨x, hx⟩ := h 1; subst a; simp [hom, dot] at hx
  · rintro n y; obtain ⟨u, v⟩ := a; by_cases un : u = 0
    · subst u; have vn : v ≠ 0 := by rintro rfl; exact n rfl
      exact ⟨(0, y / v), by
        change 0 * 0 + v * (y / v) = y
        rw [zero_mul,zero_add,mul_comm v, div_mul_cancel₀ _ vn]⟩
    · exact ⟨(y / u, 0), by
        change u * (y / u) + v * 0 = y
        rw [mul_zero,add_zero,mul_comm u, div_mul_cancel₀ _ un]⟩

private lemma four : Nat.card genuine = 4 := by
  classical
  have eq (s : Finset V) :
    (∃ f : V →+ K, Function.Surjective f ∧ s = univ.filter fun x => f x = 0) ↔
      s ∈ kernels := by
    constructor
    · rintro ⟨f, sur, rfl⟩; obtain ⟨a, e⟩ := coords f
      have eh : f = hom a := AddMonoidHom.ext e; rw [eh] at sur ⊢
      exact mem_image.mpr ⟨a, mem_erase.mpr ⟨(full a).mp sur, mem_univ _⟩, rfl⟩
    · intro h; obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact ⟨hom a, (full a).mpr (mem_erase.mp ha).1, rfl⟩
  rw [show Nat.card genuine = Nat.card (↥kernels) from
      Nat.card_congr (Equiv.subtypeEquivRight eq),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel

private lemma classify {F : Type*} (e : F ≃ genuine) (T : Fin 4 → F) (P : Fin 4 → V)
    (h : ∀ i j, P j ∈ (e (T i)).val ↔ count i j = 3) :
    Function.Bijective T ∧ ∀ i j, P j ∈ (e (T i)).val ↔ i = j := by
  have diag (i j : Fin 4) : P j ∈ (e (T i)).val ↔ i = j := by
    rw [h, sigs]
    by_cases z : i = j <;> simp [z]
  have inj : Function.Injective T := by
    intro i j eq; apply (diag i j).mp; rw [eq]
    exact (diag j j).mpr rfl
  let instFiniteCubicClasses : Finite F := Finite.of_injective e e.injective
  exact
    ⟨(Nat.bijective_iff_injective_and_card T).mpr
        ⟨inj, by rw [Nat.card_fin, Nat.card_congr e, four]⟩,
      diag⟩

private lemma reciprocal {K : Type*} [Field K] (u : K) (h : u ^ 3 + 10 * u + 1 = 0) :
    u ≠ 0 ∧ (-1 / u) ^ 3 - 10 * (-1 / u) ^ 2 - 1 = 0 := by
  have n : u ≠ 0 := by rintro rfl; simp at h
  refine ⟨n, ?_⟩; field_simp; linear_combination -h

/-- **Four cubic fields of discriminant $-4027$.**
The defining polynomials are $X^3-X^2+7X+8$, $X^3-6X^2+4X-7$,
$X^3-4X^2-2X-7$ and $X^3-10X^2-1$. Each has discriminant $-4027$,
which is squarefree, so its power order is maximal by the index formula.
At the primes $13,17,19,29$, respectively, each polynomial splits completely
at its own prime and is irreducible at the other three. In particular these
are four nonisomorphic cubic fields, not one field defined four ways.

The earlier class-group and cubic results are inputs. The first gives
$\operatorname{Cl}(\mathbf Q(\sqrt{-4027}))\simeq (\mathbf Z/3)^2$.
The second gives the cubic field generated by $u$ with $u^3+10u+1=0$;
the substitution $X=-1/u$ identifies it with the field of the fourth polynomial.
Use the unramified cubic correspondence for fundamental discriminants:
the normal closures correspond to the kernels of the surjections from this
class group to $\mathbf Z/3$. At the four unramified split primes of the
quadratic field, Artin reciprocity and factorization of the integral power
polynomial identify kernel membership with three roots in the residue field.
There are four distinct kernels. The four polynomials therefore exhaust the
cubic fields of this discriminant, and each prime class lies in just its
corresponding kernel.

Source: posed as exercises in M. M. Wood, [Asymptotics for number fields and class groups](https://swc-math.github.io/aws/2014/2014WoodNotes.pdf#page=7),
§3, Exercises 3.1–3.3, pp. 7–8. The notes give the class-field comparison.
The four-polynomial enumeration and its prime splitting tests are derived here. -/
public theorem four_cubic_fields_of_discriminant_minus_4027 :
    let C : Fin 4 → ℤ × ℤ × ℤ := ![(-1, 7, 8), (-6, 4, -7), (-4, -2, -7), (-10, 0, -1)]
    let p : Fin 4 → ℕ := ![13, 17, 19, 29]
    let N (i j : Fin 4) : ℕ :=
      let (b, c, d) := C i
      ((univ : Finset (Fin (p j))).filter fun x =>
          (x.val ^ 3 + b * (x.val : ℤ) ^ 2 + c * (x.val : ℤ) + d) % (p j : ℤ) = 0).card
    let V := (ZMod 3) × (ZMod 3)
    let H :=
      { s : Finset V //
        ∃ f : V →+ ZMod 3, Function.Surjective f ∧ s = univ.filter fun x => f x = 0 }
    Nat.Prime 4027 ∧
      (∀ i,
          let (b, c, d) := C i
          (Cubic.mk 1 b c d).discr = -4027 ∧
            Irreducible
              ((X ^ 3 + Polynomial.C b * X ^ 2 + Polynomial.C c * X + Polynomial.C d).map
                (algebraMap ℤ ℚ))) ∧
        (∀ i j, N i j = if i = j then 3 else 0) ∧
          (∀ (K : Type) [Field K] (u : K),
              u ^ 3 + 10 * u + 1 = 0 → u ≠ 0 ∧ (-1 / u) ^ 3 - 10 * (-1 / u) ^ 2 - 1 = 0) ∧
            Nat.card H = 4 ∧
              (∀ (F : Type) (e : F ≃ H) (T : Fin 4 → F) (P : Fin 4 → V),
                (∀ i j, P j ∈ (e (T i)).val ↔ N i j = 3) →
                  Function.Bijective T ∧ ∀ i j, P j ∈ (e (T i)).val ↔ i = j) := by
  intro C p N V H
  have sq : ∀ i j : Fin 4, N i j = if i = j then 3 else 0 := by decide +kernel
  refine ⟨by norm_num, ?_, sq, fun _ _ u => reciprocal u, four, ?_⟩
  · intro i; obtain ⟨b, c, d, h⟩ : ∃ b c d, coeff i = (b, c, d) := ⟨_, _, _, rfl⟩
    change
      (let (b, c, d) := coeff i
      (Cubic.mk 1 b c d).discr = -4027 ∧
        Irreducible
          ((X ^ 3 + Polynomial.C b * X ^ 2 + Polynomial.C c * X + Polynomial.C d).map
            (algebraMap ℤ ℚ)))
    rw [h]; dsimp only; constructor
    · have e := dis i; rw [h] at e; simpa [Cubic.discr] using e
    · have e := irr i; simpa [poly, h] using e
  · intro F e T P hp; apply classify e T P; intro i j; rw [hp, sq, sigs]


end FourCubicFields
