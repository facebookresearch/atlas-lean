/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Three traces in the arithmetic of an equal-coefficient weighted sextic
-/

namespace SexticFrobenius
open Matrix Polynomial Finset
private abbrev P (K : Type*) :=
  Unit ⊕ (K × K) ⊕ (K × K × K)

private def valid {K : Type*} [Field K] : P K → Prop
  | .inl _ => True
  | .inr (.inl (z, w)) => w ^ 2 = z ^ 3 + 16
  | .inr (.inr (x, z, w)) => w ^ 2 = z ^ 3 + 16 * x ^ 6 + 16

private noncomputable abbrev total (K : Type*) [Field K] :=
  Nat.card { a : P K // valid a }

private abbrev params {K : Type*} [Field K] (t : K) :=
  { p : K × K // p.2 ^ 2 = p.1 ^ 3 + t }

private lemma cubeBij (K : Type*) [Field K] [Fintype K] (h : Fintype.card K % 3 = 2) :
    Function.Bijective (fun x : K => x ^ 3) := by
  classical
  have c : (Nat.card Kˣ).Coprime 3 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
    apply (Nat.prime_three.coprime_iff_not_dvd.mpr _).symm; omega
  let e : Kˣ ≃ Kˣ := powCoprime c; have eq (u : Kˣ) : e u = u ^ 3 := rfl
  constructor
  · intro a b v; by_cases az : a = 0
    · subst a
      exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by simpa using v.symm) |>.symm
    · have bz : b ≠ 0 := by rintro rfl; simp [az] at v
      have g : Units.mk0 a az = Units.mk0 b bz :=
        e.injective (by apply Units.ext; exact v)
      exact congrArg Units.val g
  · intro y; by_cases z : y = 0
    · subst y; exact ⟨0, by norm_num⟩
    · obtain ⟨u, a⟩ := e.surjective (Units.mk0 y z); exact ⟨u, congrArg Units.val a⟩

private lemma paramCard {K : Type*} [Field K] (t : K)
    (cube : Function.Bijective (fun x : K => x ^ 3)) : Nat.card (params t) = Nat.card K := by
  let f : params t → K := fun v => v.val.2; apply Nat.card_eq_of_bijective f; constructor
  · rintro ⟨⟨z, w⟩, a⟩ ⟨⟨u, v⟩, b⟩ e; change w = v at e; subst v; apply Subtype.ext
    change (z, w) = (u, w); congr 1; apply cube.injective; linear_combination b - a
  · intro w; obtain ⟨z, h⟩ := cube.surjective (w ^ 2 - t); change z ^ 3 = w ^ 2 - t at h
    exact ⟨⟨(z, w), by change w ^ 2 = z ^ 3 + t; rw [h]; ring⟩, rfl⟩

private noncomputable def charts (K : Type*) [Field K] :
    { a : P K // valid a } ≃ Unit ⊕ params (16 : K) ⊕ Σ x : K, params (16 * x ^ 6 + 16)
    where
  toFun
    | ⟨.inl _, _⟩ => .inl ()
    | ⟨.inr (.inl (z, w)), h⟩ => .inr (.inl ⟨(z, w), h⟩)
    | ⟨.inr (.inr (x, z, w)), h⟩ =>
      .inr
        (.inr
          ⟨x,
            ⟨(z, w), by
              change w ^ 2 = z ^ 3 + 16 * x ^ 6 + 16 at h
              change w ^ 2 = z ^ 3 + (16 * x ^ 6 + 16); linear_combination h⟩⟩)
  invFun
    | .inl u => ⟨.inl u, trivial⟩
    | .inr (.inl ⟨v, h⟩) => ⟨.inr (.inl v), h⟩
    | .inr (.inr ⟨x, ⟨(z, w), h⟩⟩) =>
      ⟨.inr (.inr (x, z, w)), by
        change w ^ 2 = z ^ 3 + 16 * x ^ 6 + 16
        linear_combination h⟩
  left_inv := by rintro ⟨(u | ⟨z, w⟩ | ⟨x, z, w⟩), h⟩ <;> rfl
  right_inv := by rintro (u | ⟨⟨z, w⟩, h⟩ | ⟨x, ⟨⟨z, w⟩, h⟩⟩) <;> rfl

private lemma countInert (K : Type*) [Field K] [Fintype K] (h : Fintype.card K % 3 = 2) :
    total K = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  classical
    rw [total, Nat.card_congr (charts K), Nat.card_sum, Nat.card_sum, Nat.card_sigma]
  simp only [paramCard _ (cubeBij _ h), Nat.card_eq_fintype_card, Fintype.card_unit,
    sum_const, card_univ, smul_eq_mul]
  ring

private def endo (b : ℕ) (M : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ) :=
  Matrix.toLin' (1 - M)

private lemma traceCubic (a b : ℕ) (dim : a + 2 * b = 9)
    (M : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ) (chi : M.charpoly = (X ^ 2 + X + 1) ^ b)
    (inj : Function.Injective (endo b M)) (J : AddSubgroup (Fin (2 * b) → ℤ))
    (sub : (LinearMap.range (endo b M)).toAddSubgroup ≤ J) (ord : J.index = 81) :
    a = 1 ∧ b = 4 ∧ (a : ℤ) - b = -3 := by
  classical
  let f := endo b M; let H := LinearMap.range f; let E := LinearEquiv.ofInjective f inj
  have det := Submodule.natAbs_det_equiv H E
  change (LinearMap.det (H.subtype.comp E.toLinearMap)).natAbs = _ at det
  have fe : H.subtype.comp E.toLinearMap = f := by ext x; rfl
  rw [fe, show LinearMap.det f = (1 - M).det from LinearMap.det_toLin' _, ←
    show Matrix.scalar (Fin (2 * b)) (1 : ℤ) = 1 from map_one _, ← Matrix.eval_charpoly,
    chi] at det
  norm_num at det
  have dv := AddSubgroup.index_dvd_of_le sub; rw [ord] at dv
  change 81 ∣ Nat.card ((Fin (2 * b) → ℤ) ⧸ H) at dv; rw [← det] at dv
  have upper : b ≤ 4 := by omega
  interval_cases b <;> norm_num at *; omega

private lemma extensionRule {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (h : ¬∃ x : F, x ^ 3 = 2) : (∃ x : K, x ^ 3 = 2) ↔ 3 ∣ Module.finrank F K := by
  let f : F[X] := X ^ 3 - 2; have d : f.natDegree = 3 := by dsimp [f]; compute_degree!
  have ir : Irreducible f := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [d]; decide
    · intro x e
      exact h ⟨x, by apply sub_eq_zero.mp; simpa [f, Polynomial.IsRoot] using e⟩
  let instTwoCubicIrred : Fact (Irreducible f) := ⟨ir⟩; let T := AdjoinRoot f
  let B := AdjoinRoot.powerBasis' (show f.Monic by dsimp [f]; monicity!)
  have rk : Module.finrank F T = 3 := by
    rw [B.finrank, AdjoinRoot.powerBasis'_dim, d]
  have emb : Nonempty (T →ₐ[F] K) ↔ 3 ∣ Module.finrank F K := by
    rw [FiniteField.nonempty_algHom_iff_finrank_dvd, rk]
  rw [← emb]; constructor
  · rintro ⟨x, e⟩
    exact
      ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId F K) x
          (by simpa [f, eval₂_sub, eval₂_pow] using sub_eq_zero.mpr e)⟩
  · rintro ⟨v⟩
    have z : (AdjoinRoot.root f) ^ 3 = 2 :=
      sub_eq_zero.mp (by simpa [f, eval₂_sub, eval₂_pow] using AdjoinRoot.eval₂_root f)
    exact ⟨v (AdjoinRoot.root f), by rw [← map_pow, z, map_ofNat]⟩

private def check (p : ℕ) [Fact p.Prime] (a : P (ZMod p)) : Bool :=
  match a with
  | .inl _ => true
  | .inr (.inl (z, w)) => decide (w ^ 2 = z ^ 3 + 16)
  | .inr (.inr (x, z, w)) => decide (w ^ 2 = z ^ 3 + 16 * x ^ 6 + 16)

private lemma verify (p : ℕ) [Fact p.Prime] :
    total (ZMod p) = ((univ : Finset (P (ZMod p))).filter (fun x => check p x)).card := by
  classical
  have e :=
    Equiv.subtypeEquivRight
      (fun x : P (ZMod p) =>
        (show valid x ↔ check p x = true by
          rcases x with (u | ⟨z, w⟩ | ⟨x, z, w⟩) <;> simp [check, valid]))
  rw [total, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

private instance instSexticFive : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private instance instSexticSeven : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private instance instSexticThirteen : Fact (Nat.Prime 13) :=
  ⟨by decide⟩

private instance instSexticThirtyOne : Fact (Nat.Prime 31) :=
  ⟨by decide⟩

private lemma counts :
    total (ZMod 5) = 31 ∧
      total (ZMod 7) = 29 ∧ total (ZMod 13) = 131 ∧ total (ZMod 31) = 1241 :=
  by simp only [verify]; decide +kernel

/-- **Three Frobenius traces for the equal-coefficient sextic.**
For $p\ge5$ and $q=p^e$, consider $w^2=z^3+16x^6+16y^6$ in weights
$(1,1,2,3)$. Its two charts are $y=1$ and $(x,y)=(1,0)$, with one more
point $(0:0:1:1)$. When $q=2\pmod3$, cubing is bijective and the count is
$q^2+q+1$. When $q=1\pmod3$, assume good reduction with the geometric
Picard action specializing to identity if $2$ is a cube and to a generator
of the cubic group otherwise. Assume the trace formula $q^2+qT+1$ and the
rank-nine Picard lattice comparison: if the fixed rank is $a$ and there
are $b$ copies of the two-dimensional cyclotomic representation, then
$a+2b=9$ and $T=a-b$ for a generator. On the norm kernel its matrix $M$
has characteristic polynomial $(X^2+X+1)^b$. The image of $1-M$ is
contained in the difference lattice of index $81$ in that kernel.

Evaluation at $X=1$ gives $81\mid3^b$, hence $a=1,b=4$. The full
characteristic polynomial is $(X-1)(X^2+X+1)^4$. Thus $T=9$ if $2$ is a
cube and $T=-3$ otherwise. A noncube $2$ in the base field becomes a cube
exactly in extension degrees divisible by three. Direct counts at
$p=5,7,13,31$ give $31,29,131,1241$ without Picard assumptions.

Source: A. Várilly-Alvarado, [Arithmetic of del Pezzo surfaces](https://math.rice.edu/~av15/Files/LeidenLectures.pdf#page=19),
§§1.5.3–4 and 3.5, pp. 7–8 and 16–19. The sextic and order-$81$ quotient
are given in the notes. The traces and finite-field counts are derived here. -/
public theorem frobenius_traces_for_the_degree_one_sextic_with_equal_coefficients :
    let C (K : Type) [Field K] :=
      Nat.card
        { u : Unit ⊕ (K × K) ⊕ (K × K × K) //
          match u with
          | .inl _ => True
          | .inr (.inl (z, w)) => w ^ 2 = z ^ 3 + 16
          | .inr (.inr (x, z, w)) => w ^ 2 = z ^ 3 + 16 * x ^ 6 + 16 }
    (∀ (K : Type) [Field K] [Fintype K],
        Fintype.card K % 3 = 2 → C K = Fintype.card K ^ 2 + Fintype.card K + 1) ∧
      (∀ (K : Type) [Field K] [Fintype K] (a b : ℕ)
          (M : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ) (J : AddSubgroup (Fin (2 * b) → ℤ)),
          let U := Matrix.toLin' (1 - M)
          let q : ℤ := Fintype.card K
          a + 2 * b = 9 →
            M.charpoly = (X ^ 2 + X + 1) ^ b →
              Function.Injective U →
                U.range.toAddSubgroup ≤ J →
                  J.index = 81 →
                    (let _ := Classical.propDecidable;
                      (C K : ℤ) =
                        q ^ 2 + q * (if ∃ x : K, x ^ 3 = 2 then 9 else (a : ℤ) - b) + 1) →
                      a = 1 ∧
                        b = 4 ∧
                          (X - 1 : ℤ[X]) ^ a * M.charpoly =
                              (X - 1) * (X ^ 2 + X + 1) ^ 4 ∧
                            (let _ := Classical.propDecidable;
                            (C K : ℤ) =
                              q ^ 2 + q * (if ∃ x : K, x ^ 3 = 2 then 9 else -3) + 1)) ∧
        (∀ (F K : Type) [Field F] [Field K] [Algebra F K] [Finite K],
            (¬∃ x : F, x ^ 3 = 2) → ((∃ x : K, x ^ 3 = 2) ↔ 3 ∣ Module.finrank F K)) ∧
          (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
          let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
          let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
          let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
          C (ZMod 5) = 31 ∧ C (ZMod 7) = 29 ∧ C (ZMod 13) = 131 ∧ C (ZMod 31) = 1241) := by
  intro _
  refine ⟨fun K _ _ e => countInert K e, ?_, fun _ _ _ _ _ _ h => extensionRule h, counts⟩
  intro K _ _ a b M J _ q dim pol inj sub idx eq
  obtain ⟨ha, hb, trace⟩ := traceCubic a b dim M pol inj J sub idx
  refine ⟨ha, hb, by rw [pol, ha, hb, pow_one], ?_⟩; rw [trace] at eq; exact eq


end SexticFrobenius
