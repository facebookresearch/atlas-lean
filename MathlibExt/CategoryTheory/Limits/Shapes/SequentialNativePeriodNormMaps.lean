/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodNormAlgebra
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Native categorical geometric norm maps

For an endomorphism \(t\) in a preadditive category, interpret the geometric
ring norm in the native endomorphism ring as an actual morphism. Its finite
power sum is natural under actual intertwiners and additive functors.

The native endomorphism multiplication convention gives the required actual
postcomposition factorization
\[
(1-t^d)N_{d,k}(t)=1-t^{dk}.
\]
These are genuine morphism equations; no square or factorization is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {C : Type uC} [Category.{vC} C] [Preadditive C]

/-- **The actual native categorical geometric norm.** For an object \(M\),
endomorphism \(t:M\to M\), and \(d,k\in\mathbb N\), define
\[
N_{d,k}(t)=\sum_{j<k}t^{dj}:M\to M.
\]
The powers and sum are taken in the native endomorphism ring.

Source: derived here. -/
def normMap {M : C} (t : M ⟶ M) (d k : ℕ) : M ⟶ M :=
  (ringNorm (End.of t) d k).asHom

/-- **The original finite morphism sum of the native norm.** For \(M,t,d,k\),
\[
N_{d,k}(t)=\sum_{j<k}((\operatorname{End.of}t)^{dj}).\mathrm{asHom}.
\]

Source: derived here. -/
theorem normMap_as_sum {M : C} (t : M ⟶ M) (d k : ℕ) :
    normMap t d k = ∑ j ∈ Finset.range k, ((End.of t) ^ (d * j)).asHom := by
  simp only [normMap, ringNorm, End.sum_asHom]

/-- **The one-block native norm is the identity.** For \(M,t,d\),
\[
N_{d,1}(t)=1_M.
\]

Source: derived here. -/
@[simp]
theorem normMap_one {M : C} (t : M ⟶ M) (d : ℕ) : normMap t d 1 = 𝟙 M := by
  simp [normMap]

/-- **The zero-block native norm is zero.** For \(M,t,d\),
\[
N_{d,0}(t)=0.
\]

Source: derived here. -/
@[simp]
theorem normMap_zero {M : C} (t : M ⟶ M) (d : ℕ) : normMap t d 0 = 0 := by
  simp [normMap]

/-- **The actual native norm recurrence.** For \(M,t,d,k\),
\[
N_{d,k+1}(t)=N_{d,k}(t)+t^{dk}.
\]

Source: derived here. -/
theorem normMap_succ {M : C} (t : M ⟶ M) (d k : ℕ) :
    normMap t d (k + 1) = normMap t d k + ((End.of t) ^ (d * k)).asHom := by
  simp [normMap, ringNorm_succ]

/-- **The actual postcomposition geometric factorization.** For \(M,t,d,k\),
\[
(1_M-t^d)\,N_{d,k}(t)=1_M-t^{dk}.
\]
The proof uses the native opposite multiplication convention of endomorphisms,
so the displayed order is the actual categorical composition order.

Source: derived here. -/
theorem one_sub_power_comp_norm {M : C} (t : M ⟶ M) (d k : ℕ) :
    (𝟙 M - ((End.of t) ^ d).asHom) ≫ normMap t d k =
      𝟙 M - ((End.of t) ^ (d * k)).asHom := by
  have h := congrArg (fun x : End M => x.asHom) (ringNorm_mul_one_sub (End.of t) d k)
  simpa [normMap, End.mul_asHom] using h

/-- **Actual endomorphism intertwiners commute with the geometric norm.**
For \(t:M\to M\), \(u:N\to N\), and \(a:M\to N\) with \(ta=au\),
\[
N_{d,k}(t)a=aN_{d,k}(u).
\]
No invertibility or finite-word comparison is a hypothesis.

Source: derived here. -/
theorem normMap_naturality {M N : C} (t : M ⟶ M) (u : N ⟶ N)
    (a : M ⟶ N) (ha : t ≫ a = a ≫ u) (d k : ℕ) :
    normMap t d k ≫ a = a ≫ normMap u d k := by
  have hp : ∀ n, ((End.of t) ^ n).asHom ≫ a = a ≫ ((End.of u) ^ n).asHom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        simp only [pow_succ', End.mul_asHom]
        rw [Category.assoc, ha, ← Category.assoc, ih, Category.assoc]
  simp only [normMap_as_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact hp (d * j)

/-- **Additive coefficient functors preserve the actual geometric norm.**
For preadditive \(C,E\), an additive \(F:C\to E\), and \(M,t,d,k\),
\[
F(N_{d,k}(t))=N_{d,k}(F(t)).
\]
Only actual finite sums and native powers are used; no limit preservation is
needed for this coefficient-map law.

Source: derived here. -/
theorem map_normMap {E : Type uE} [Category.{vE} E] [Preadditive E]
    (F : C ⥤ E) [F.Additive] {M : C} (t : M ⟶ M) (d k : ℕ) :
    F.map (normMap t d k) = normMap (F.map t) d k := by
  have hp : ∀ n, F.map ((End.of t) ^ n).asHom = ((End.of (F.map t)) ^ n).asHom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', End.mul_asHom, F.map_comp, ih]
  simp only [normMap_as_sum, F.map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact hp (d * j)

/-- **The actual two-block categorical norm.** For \(M,t,d\),
\[
N_{d,2}(t)=1_M+t^d.
\]

Source: derived here. -/
theorem normMap_two {M : C} (t : M ⟶ M) (d : ℕ) :
    normMap t d 2 = 𝟙 M + ((End.of t) ^ d).asHom := by
  simpa using normMap_succ t d 1

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
