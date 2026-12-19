/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FiveVeluFibers
open WeierstrassCurve Polynomial

/-- The symmetric integral level-three equation in two elliptic invariants. -/
@[expose] public def levelThree {R : Type*} [CommRing R] (x y : R) : R :=
  x ^ 4 + y ^ 4 - x ^ 3 * y ^ 3 + 2232 * x ^ 2 * y ^ 2 * (x + y) -
    1069956 * x * y * (x ^ 2 + y ^ 2) + 36864000 * (x ^ 3 + y ^ 3) +
    2587918086 * x ^ 2 * y ^ 2 + 8900222976000 * x * y * (x + y) +
    452984832000000 * (x ^ 2 + y ^ 2) - 770845966336000000 * x * y +
    1855425871872000000000 * (x + y)

/-- Eliminating a level-three parameter gives the same equation in every characteristic. -/
private lemma param {K : Type*} [Field K] (s : K) (hs : s ≠ 0) :
    levelThree ((s + 27) * (s + 243) ^ 3 / s ^ 3) ((s + 27) * (s + 3) ^ 3 / s) = 0 := by
  unfold levelThree; field_simp [hs]; ring

private instance p103 : Fact (Nat.Prime 103) := ⟨by decide⟩
private abbrev F := ZMod 103
private def sources : Fin 5 → F := ![10, 22, 39, 64, 100]
private def roots : Fin 5 → List F := ![[6, 38, 77, 88], [17, 50, 91, 102], [64, 67, 83, 100],
  [25, 39, 71, 100], [39, 52, 54, 64]]
private def M : Fin 5 → Fin 5 → F := ![![0, 76, 27, 94, 1], ![76, 95, 85, 8, 0],
  ![27, 85, 32, 69, 0], ![94, 8, 69, -1, 0], ![1, 0, 0, 0, 0]]
private def A (i : Fin 5) := 3 * (sources i / (1728 - sources i))
private def B (i : Fin 5) := 2 * (sources i / (1728 - sources i))
private def J (a b : F) := 1728 * 4 * a ^ 3 / (4 * a ^ 3 + 27 * b ^ 2)
private def div3 (a b r : F) := 3 * r ^ 4 + 6 * a * r ^ 2 + 12 * b * r - a ^ 2
private def quot (a b r : F) :=
  J (a - 10 * (3 * r ^ 2 + a)) (b - 14 * (5 * r ^ 3 + 3 * a * r + 2 * b))
private def fiber (i : Fin 5) := ((List.finRange 103).filter fun r => div3 (A i) (B i) r = 0).map
  (quot (A i) (B i))
private lemma fibers : ∀ i, (fiber i).Perm (roots i) ∧ (roots i).Nodup ∧ (roots i).length = 4 ∧
    J (A i) (B i) = sources i := by decide +kernel
private def ev (m : Fin 5 → Fin 5 → F) (x y : F) :=
  ∑ a, ∑ b, m a b * x ^ a.val * y ^ b.val
private lemma evFive {K : Type*} [Field K] (u : Fin 5 → K) (inject : Function.Injective u)
    (c : Fin 5 → K) (h : ∀ i, ∑ a : Fin 5, c a * (u i) ^ a.val = 0) : ∀ a, c a = 0 := by
  let Q : K[X] := ∑ a : Fin 5, C (c a) * X ^ a.val
  have hd : Q.natDegree ≤ 4 := by
    apply natDegree_sum_le_of_forall_le; intro i _
    apply (natDegree_mul_le ..).trans; simpa using (show i.val ≤ 4 by omega)
  have van (i : Fin 5) : Q.IsRoot (u i) := by simp [IsRoot.def, Q, eval_finsetSum, h]
  have zero : Q = 0 := by
    classical
    by_contra hn
    have ss : Finset.univ.image u ⊆ Q.roots.toFinset := fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (van i))
    have card := (Finset.card_le_card ss).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' Q))
    rw [Finset.card_image_of_injective _ inject, Finset.card_univ, Fintype.card_fin] at card; omega
  intro a
  have h0 := congrArg (fun q : K[X] => q.coeff a.val) zero
  simpa [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using h0
private lemma whole (x y : F) : ev M x y = levelThree x y := by
  unfold levelThree
  rw [show (2232 : F) = 69 by decide +kernel,
    show (1069956 : F) = -8 by decide +kernel,
    show (36864000 : F) = 94 by decide +kernel,
    show (2587918086 : F) = 32 by decide +kernel,
    show (8900222976000 : F) = 85 by decide +kernel,
    show (452984832000000 : F) = 27 by decide +kernel,
    show (770845966336000000 : F) = -95 by decide +kernel,
    show (1855425871872000000000 : F) = 76 by decide +kernel]
  simp [ev, Fin.sum_univ_succ, M]; ring
private lemma sample : ∀ (i j : Fin 5), ev M (sources i) (j.val : F) =
    ((roots i).map fun r => (j.val : F) - r).prod := by decide +kernel
private lemma uniq (N : Fin 5 → Fin 5 → F) (h : ∀ (i j : Fin 5), ev N (sources i) (j.val : F) =
    ((roots i).map fun r => (j.val : F) - r).prod) : N = M := by
  have si : Function.Injective sources := (by decide : ∀ i j, sources i=sources j → i=j)
  have si' : Function.Injective (fun j : Fin 5 => (j.val : F)) :=
    (by decide : ∀ i j : Fin 5, (i.val : F)=(j.val : F) → i=j)
  have eq (i j : Fin 5) := (h i j).trans (sample i j).symm
  have rows (j a : Fin 5) : (∑ b : Fin 5, (N a b - M a b) * (j.val : F)^b.val)=0 := by
    apply evFive sources si _ _ a
    intro i; have hh := sub_eq_zero.mpr (eq i j)
    simpa only [ev, ←Finset.sum_sub_distrib, Finset.sum_mul, sub_mul, mul_right_comm] using hh
  funext a b; apply sub_eq_zero.mp; exact evFive _ si' _ (fun j => rows j a) b

private def flex {K : Type*} [Field K] (t : K) : WeierstrassCurve K :=
  ⟨t + 27, 0, (t + 27) ^ 2, 0, 0⟩
private def quotient {K : Type*} [Field K] (t : K) : WeierstrassCurve K :=
  let a := t + 27
  let b := a ^ 2
  ⟨a, 0, b, -5 * a * b, -b * (a ^ 3 + 7 * b)⟩
private lemma genericFiber {K : Type*} [Field K] (t : K) (ht : t ≠ 0) (h : t + 27 ≠ 0) :
    ∃ (_e : (flex t).IsElliptic) (_q : (quotient t).IsElliptic),
      (flex t).j = (t + 27) * (t + 3) ^ 3 / t ∧
      (quotient t).j = (t + 27) * (t + 243) ^ 3 / t ^ 3 ∧
      levelThree (quotient t).j (flex t).j = 0 := by
  have d : (flex t).Δ = t * (t + 27) ^ 8 := by
    unfold flex WeierstrassCurve.Δ b₂ b₄ b₆ b₈; dsimp; ring
  have e : (quotient t).Δ = t ^ 3 * (t + 27) ^ 8 := by
    unfold quotient WeierstrassCurve.Δ b₂ b₄ b₆ b₈; dsimp; ring
  have d₄ : (flex t).c₄ = (t + 27) ^ 3 * (t + 3) := by
    unfold flex c₄ b₂ b₄; dsimp; ring
  have e₄ : (quotient t).c₄ = (t + 27) ^ 3 * (t + 243) := by
    unfold quotient c₄ b₂ b₄; dsimp; ring
  have se : (flex t).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (d ▸ mul_ne_zero ht (pow_ne_zero _ h))⟩
  have sq : (quotient t).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (e ▸ mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ h))⟩
  refine ⟨se, sq, ?_⟩
  have j1 : (flex t).j = (t + 27) * (t + 3) ^ 3 / t := by
    rw [WeierstrassCurve.j_eq, d, d₄]; field_simp [ht, h]
  have j2 : (quotient t).j = (t + 27) * (t + 243) ^ 3 / t ^ 3 := by
    rw [WeierstrassCurve.j_eq, e, e₄]; field_simp [ht, h]
  exact ⟨j1, j2, by rw [j1,j2]; exact param t ht⟩
end FiveVeluFibers
open FiveVeluFibers WeierstrassCurve

/-- **Recover the level-three modular polynomial from five Vélu fibers over 103.**
At invariants $10,22,39,64,100$ the four degree-three quotients have invariants
$(6,38,77,88)$, $(17,50,91,102)$, $(64,67,83,100)$, $(25,39,71,100)$, and $(39,52,54,64)$,
respectively. These five monic quartics determine the whole modular polynomial modulo 103.
Write $\Phi_3(X,Y)\equiv\sum_{0\le i,j\le4}c_{ij}X^iY^j$. For $i=0,\dots,4$ the vectors
$(c_{i0},\dots,c_{i4})$ are $(0,76,27,94,1)$, $(76,95,85,8,0)$, $(27,85,32,69,0)$,
$(94,8,69,-1,0)$ and $(1,0,0,0,0)$.
The integral relation vanishes on the two invariants of the level-three parameter family.

Source: derived from the interpolation step posed as an exercise in Andrew Sutherland,
MIT 18.783 Elliptic Curves, Spring 2021, Problem Set 12, Problem 2, p. 2,
<https://math.mit.edu/classes/18.783/2021/ProblemSet12.pdf#page=2>. The five fibers and the
coefficient matrix are computed here. -/
public theorem phi_three_from_five_velu_fibers_over_103 :
    letI prime103 : Fact (Nat.Prime 103) := ⟨by decide⟩
    let js : Fin 5 → ZMod 103 := ![10, 22, 39, 64, 100]
    let ys : Fin 5 → List (ZMod 103) := ![[6, 38, 77, 88], [17, 50, 91, 102], [64, 67, 83, 100],
      [25, 39, 71, 100], [39, 52, 54, 64]]
    let m : Fin 5 → Fin 5 → ZMod 103 := ![![0, 76, 27, 94, 1], ![76, 95, 85, 8, 0],
      ![27, 85, 32, 69, 0], ![94, 8, 69, -1, 0], ![1, 0, 0, 0, 0]]
    let eval (N : Fin 5 → Fin 5 → ZMod 103) (x y : ZMod 103) :=
      ∑ a, ∑ b, N a b * x ^ a.val * y ^ b.val
    (∀ (K : Type) [Field K] (t : K), t ≠ 0 → t + 27 ≠ 0 →
      let a := t + 27
      let b := a ^ 2
      let W : WeierstrassCurve K := ⟨a, 0, b, 0, 0⟩
      let Q : WeierstrassCurve K := ⟨a, 0, b, -5 * a * b, -b * (a ^ 3 + 7 * b)⟩
      ∃ (_e : W.IsElliptic) (_q : Q.IsElliptic), W.j = (t + 27) * (t + 3) ^ 3 / t ∧
        Q.j = (t + 27) * (t + 243) ^ 3 / t ^ 3 ∧ levelThree Q.j W.j = 0) ∧
    (∀ i, let k := js i / (1728 - js i)
      let a := 3 * k
      let b := 2 * k
      let J (A B : ZMod 103) := 1728 * 4 * A ^ 3 / (4 * A ^ 3 + 27 * B ^ 2)
      let ker := (List.finRange 103).filter fun r =>
        3 * r ^ 4 + 6 * a * r ^ 2 + 12 * b * r - a ^ 2 = 0
      (ker.map fun r => J (a - 10 * (3 * r ^ 2 + a))
        (b - 14 * (5 * r ^ 3 + 3 * a * r + 2 * b))).Perm
        (ys i) ∧ (ys i).Nodup ∧ (ys i).length = 4 ∧ J a b = js i) ∧
    (∀ x y, eval m x y = levelThree x y) ∧
    (∀ i y, eval m (js i) y = ((ys i).map fun r => y - r).prod) ∧
    ∀ N, (∀ (i j : Fin 5), eval N (js i) (j.val : ZMod 103) =
      ((ys i).map fun r => (j.val : ZMod 103) - r).prod) → N = m := by
  exact ⟨fun _ _ => genericFiber, fibers, whole,
    (by decide +kernel : ∀ i (y : F), ev M (sources i) y = ((roots i).map fun r => y - r).prod),
    uniq⟩
end MetaMathlibExt
