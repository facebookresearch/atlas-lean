/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# The degree-two correspondence at the supersingular invariants in characteristic thirty-seven
-/
namespace SupersingularThirtySeven
open Finset Matrix
private abbrev I :=
  Fin 3

private abbrev K :=
  QuadraticAlgebra (ZMod 37) 15 0

private def s : K :=
  QuadraticAlgebra.omega

private def v : I → K :=
  ![8, 3 + s, 3 - s]

private def e : I → I → K :=
  ![![11, 32 + 3 * s, 32 - 3 * s], ![24 + 7 * s, 12 + 2 * s, 2 - 9 * s],
    ![24 - 7 * s, 12 - 2 * s, 2 + 9 * s]]

private def dst : I → I → I :=
  ![![0, 1, 2], ![0, 2, 2], ![0, 1, 1]]

private def dual : I → I → I :=
  ![![0, 0, 0], ![1, 1, 2], ![2, 1, 2]]

private def fr : I → I :=
  ![0, 2, 1]

private def fe : I → I → I :=
  ![![0, 2, 1], ![0, 1, 2], ![0, 1, 2]]

private def A : Matrix I I ℤ :=
  !![1, 1, 1; 1, 0, 2; 1, 2, 0]

private lemma facts :
    (∀ i : I,
        (256 : K) ^ 3 * (e i 0 + e i 1 + e i 2) = -3 * 256 ^ 2 ∧
          256 ^ 3 * (e i 0 * e i 1 + e i 0 * e i 2 + e i 1 * e i 2) = 3 * 256 - v i ∧
            256 ^ 3 * (e i 0 * e i 1 * e i 2) = -1) ∧
      (∀ i j : I,
          (1 + 16 * e i j) ^ 3 = v (dst i j) * (e i j) ^ 2 ∧
            4096 * e i j * e (dst i j) (dual i j) = 1 ∧
              (e i j) ^ 37 = e (fr i) (fe i j) ∧ ((e i j) ^ 37 = e i j ↔ i = 0 ∧ j = 0)) ∧
        (∀ a b c d : I, e a b = e c d → a = c ∧ b = d) ∧
          (∀ i j : I, A i j = ((univ : Finset I).filter fun k => dst i k = j).card) ∧
            (∀ i : I, (v i) ^ 37 = v (fr i)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

private lemma fac {F : Type*} [Field F] (f : K →+* F) (t : F) (i : I) :
    (1 + 256 * t) ^ 3 - f (v i) * t =
      256 ^ 3 * ((t - f (e i 0)) * (t - f (e i 1)) * (t - f (e i 2))) := by
  obtain ⟨a, b, c⟩ := facts.1 i
  have a' := congrArg f a; have b' := congrArg f b; have c' := congrArg f c
  simp only [map_mul, map_ofNat, map_pow, map_add, map_sub, map_neg, map_one] at a' b' c'
  linear_combination t ^ 2 * a' - t * b' + c'

private lemma iffRoot {F : Type*} [Field F] (f : K →+* F) (t : F) (i : I) :
    (1 + 256 * t) ^ 3 = f (v i) * t ↔ ∃ j : I, t = f (e i j) := by
  have nz : (256 : F) ≠ 0 := by
    have h : ((256 : K) * 12) = 1 := by decide +kernel
    have z := congrArg f h; rw [map_mul, map_ofNat, map_ofNat, map_one] at z; intro he
    rw [he, zero_mul] at z; exact zero_ne_one z
  rw [← sub_eq_zero, fac]
  simp only [mul_eq_zero, pow_ne_zero 3 nz, false_or, sub_eq_zero]; constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨j, h⟩; fin_cases j
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    exact Or.inr h

private lemma walks (n : ℕ) : (A ^ (n + 1)).trace = 3 ^ (n + 1) + (-2) ^ (n + 1) := by
  let J : Matrix I I ℤ := !![1, 1, 1; 1, 1, 1; 1, 1, 1]
  let K : Matrix I I ℤ := !![0, 0, 0; 0, 1, -1; 0, -1, 1]
  have j : J * A = (3 : ℤ) • J := by decide +kernel
  have k : K * A = (-2 : ℤ) • K := by decide +kernel
  have e (n : ℕ) :
    (6 : ℤ) • A ^ (n + 1) = (2 * 3 ^ (n + 1) : ℤ) • J + (3 * (-2) ^ (n + 1) : ℤ) • K := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      rw [pow_succ A (n + 1), ← smul_mul_assoc, ih, add_mul, smul_mul_assoc,
        smul_mul_assoc, j, k, smul_smul, smul_smul, pow_succ (3 : ℤ) (n + 1),
        pow_succ (-2 : ℤ) (n + 1)]
      congr 2 <;> ring
  have eq := congrArg Matrix.trace (e n)
  rw [trace_smul, trace_add, trace_smul, trace_smul] at eq
  have a : J.trace = 3 := by decide +kernel
  have b : K.trace = 2 := by decide +kernel
  rw [a, b] at eq; change 6 * _ = 2 * _ * 3 + 3 * _ * 2 at eq; omega

/-- **The nine directed two-isogenies in characteristic thirty-seven.**
Let $s^2=15$ in $\mathbf F_{37^2}$. The three supersingular invariants are $8,3+s,3-s$.
For the noncuspidal level-two parameter $t$, the source and target are
$j=(1+256t)^3/t$ and $j'=(1+16t)^3/t^2$. The dual parameter is $1/(4096t)$.
In the order $8,3+s,3-s$, the matrix of directed edge multiplicities is
$$A=\begin{pmatrix}1&1&1\\1&0&2\\1&2&0\end{pmatrix}.$$
Its eigenvalues are $3,0,-2$. For $n\ge1$ the number of closed directed walks of
length $n$, counted with their starting vertices, is $3^n+(-2)^n$.

The unique rational parameter is the self-dual loop $t=11$ above $8$. The other
parameters above $8$ are $32+3s$ and $32-3s$. From $3+s$ to $8$ the parameter is
$24+7s$, and the two edges from $3+s$ to $3-s$ have parameters $12+2s$ and $2-9s$.
Frobenius gives the edges above $3-s$ by sending $s$ to $-s$. The three distinct
roots of each source cubic exhaust its parameters even after extending the field.

Source: F. Calegari, [Congruences between modular forms](https://swc-math.github.io/aws/2013/2013CalegariLectureNotes.pdf#page=31),
§§3.2–3.3, pp. 30–31, and §4.1, pp. 41–42. The three invariants and level-two
modular relation are inputs. The edges, duality checks and walk counts are derived here.
-/
public theorem
  the_two_isogeny_correspondence_on_three_supersingular_invariants_at_thirty_seven :
    let K := QuadraticAlgebra (ZMod 37) 15 0
    let s : K := QuadraticAlgebra.omega
    let v : Fin 3 → K := ![8, 3 + s, 3 - s]
    let e : Fin 3 → Fin 3 → K :=
      ![![11, 32 + 3 * s, 32 - 3 * s], ![24 + 7 * s, 12 + 2 * s, 2 - 9 * s],
        ![24 - 7 * s, 12 - 2 * s, 2 + 9 * s]]
    let dst : Fin 3 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 2], ![0, 1, 1]]
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 1, 0, 2; 1, 2, 0]
    (∀ a : ZMod 37, a ^ 2 ≠ 15) ∧
      (∀ (F : Type) [Field F] (f : K →+* F) (t : F) (i : Fin 3),
          (1 + 256 * t) ^ 3 = f (v i) * t ↔ ∃ j : Fin 3, t = f (e i j)) ∧
        (∀ a b c d, e a b = e c d → a = c ∧ b = d) ∧
          (∀ i j,
              (1 + 16 * e i j) ^ 3 = v (dst i j) * (e i j) ^ 2 ∧
                (∃ k, 4096 * e i j * e (dst i j) k = 1 ∧ dst (dst i j) k = i) ∧
                  (e i j) ^ 37 =
                      e (![0, 2, 1] i)
                        ((![![0, 2, 1], ![0, 1, 2], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) i
                          j) ∧
                    ((e i j) ^ 37 = e i j ↔ i = 0 ∧ j = 0)) ∧
            (∀ i j, A i j = ((univ : Finset (Fin 3)).filter fun k => dst i k = j).card) ∧
              (∀ i : Fin 3, (v i) ^ 37 = v (![0, 2, 1] i)) ∧
                ∀ n : ℕ, (A ^ (n + 1)).trace = 3 ^ (n + 1) + (-2) ^ (n + 1) := by
  intro K s v e dst A
  refine
    ⟨by decide +kernel, fun F _ => @iffRoot F _, facts.2.2.1, ?_, facts.2.2.2.1,
      facts.2.2.2.2, walks⟩
  intro i j; obtain ⟨a, b, c, d⟩ := facts.2.1 i j
  exact
    ⟨a,
      ⟨dual i j, b,
        (by decide +kernel :
            ∀ i j,
              SupersingularThirtySeven.dst (SupersingularThirtySeven.dst i j) (dual i j) =
                i)
          i j⟩,
      c, d⟩


end SupersingularThirtySeven
