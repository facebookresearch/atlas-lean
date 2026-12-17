/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Vertex expansion from the Parvaresh–Vardy graph

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.4, Equation (5.9) and Theorem 5.34, pp. 155–157: the PV neighbor graph expands every K≤h^m by
q−nmh. Here a determinant argument proves that profile and a sharper degree-dependent loss;
neither refinement of the proof nor the new constant is attributed to the book. -/

namespace Cslib.CodingTheory.PVExpansion

open Polynomial AdjoinRoot Matrix Module Finset
open scoped Matrix

variable {F : Type*} [Field F] {m h K : ℕ}

/-- **Labeled Parvaresh–Vardy neighbor.** Fix a monic irreducible $E$ of degree $n$ over a
field and take a message $f$ of degree below $n$. For powering base $h$, width $m$ and label
$y$, retain $y$ and evaluate the $m$ polynomial remainders $f^{h^i}\bmod E$ at $y$. The
formula also defines the map outside the stipulated message domain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.4, Equation (5.9), pp. 155–156: for degree-<n messages the right endpoint includes y and the
m evaluations of powers h^i reduced modulo the fixed degree-n irreducible. Here polynomial
remainders implement the monic case and the formula is defined on arbitrary polynomial inputs.
-/
@[expose] public noncomputable def neighbor (E : F[X]) (h m : ℕ) (f : F[X]) (y : F) :
    F × (Fin m → F) := (y, fun i ↦ ((f ^ (h ^ i.val)) %ₘ E).eval y)

/-- **Distinct neighbors of a message set.** For a finite field with decidable equality, a
modulus $E$, a power $h$, a width $m$ and a finite set of messages $S$, take the union of
their neighbors over every field label. Repeated right vertices are counted only once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.4, Equation (5.9) and Theorem 5.34, pp. 155–156: expansion concerns distinct right endpoints.
Here the union over every message and every field label retains the label as part of the
endpoint but counts identical endpoints only once. -/
@[expose] public noncomputable def neighborhood [Fintype F] [DecidableEq F] (E : F[X])
    (h m : ℕ) (S : Finset F[X]) : Finset (F × (Fin m → F)) :=
  S.biUnion fun f ↦ univ.image (neighbor E h m f)

private def digit (hk : K ≤ h ^ m) (j : Fin K) : Fin m → Fin h :=
  finFunctionFinEquiv.symm (j.castLE hk)

private def term {R : Type*} [CommMonoid R] (hk : K ≤ h ^ m) (j : Fin K) (z : Fin m → R) : R :=
  ∏ i, z i ^ (digit hk j i).val

private noncomputable def mat (E : F[X]) (hk : K ≤ h ^ m) (f : Fin K → F[X]) :
    Matrix (Fin K) (Fin K) F[X] := of fun i j ↦ term hk j (fun l ↦ (f i ^ (h ^ l.val)) %ₘ E)

private lemma matrix_regular {E : F[X]} (hE : Irreducible E) (hk : K ≤ h ^ m) {f : Fin K → F[X]}
    (hi : Function.Injective f) (hf : ∀ i, (f i).degree < E.degree) : (mat E hk f).det ≠ 0 := by
  let := Fact.mk hE
  have hinj : Function.Injective (fun i ↦ mk E (f i)) := by
    intro i j he
    by_contra hn
    have hle := degree_le_of_dvd (mk_eq_mk.mp he) (sub_ne_zero.mpr (hi.ne hn))
    exact (not_lt_of_ge hle) ((degree_sub_le ..).trans_lt (max_lt (hf i) (hf j)))
  have hm : (mk E).mapMatrix (mat E hk f) = vandermonde (fun i ↦ mk E (f i)) := by
    ext i j
    change mk E (∏ l, ((f i ^ (h ^ l.val)) %ₘ E) ^ (digit hk j l).val) = mk E (f i) ^ j.val
    simp only [map_prod, map_pow, modByMonic_eq_sub_mul_div, map_sub, map_mul, mk_self,
      zero_mul, sub_zero, ← pow_mul, prod_pow_eq_pow_sum]
    congr 1
    simp only [Nat.mul_comm (h ^ _) _, ← finFunctionFinEquiv_apply_val, digit,
      Equiv.apply_symm_apply, Fin.val_castLE]
  intro hz
  apply (det_vandermonde_ne_zero_iff.mpr hinj)
  rw [← hm, ← RingHom.map_det, hz, map_zero]

private noncomputable def interpolate {A : ℕ} (hk : K ≤ h ^ m) (T : Finset (F × (Fin m → F))) :
    (Fin K → degreeLT F A) →ₗ[F] (T → F) where
  toFun c z := ∑ j, term hk j z.val.2 * (c j).val.eval z.val.1
  map_add' c d := by funext z; simp [mul_add, sum_add_distrib]
  map_smul' r c := by funext z; simp [← mul_sum, mul_left_comm (term hk _ _) r]

private lemma term_degree {E : F[X]} (hm : E.Monic) (hE : Irreducible E) (hk : K ≤ h ^ m)
    (f : F[X]) (j : Fin K) :
    (term hk j (fun i ↦ (f ^ (h ^ i.val)) %ₘ E)).natDegree ≤ m * ((h - 1) * (E.natDegree - 1)) := by
  apply (natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ _i : Fin m, (h - 1) * (E.natDegree - 1) := sum_le_sum fun i _ ↦
      natDegree_pow_le.trans (Nat.mul_le_mul (Nat.le_sub_one_of_lt (digit hk j i).isLt)
        (Nat.le_sub_one_of_lt (natDegree_modByMonic_lt _ hm hE.ne_one)))
    _ = _ := by simp

private lemma eval_injective [Fintype F] [DecidableEq F] {E : F[X]} (hm : E.Monic)
    (hE : Irreducible E) (S : Finset F[X]) (hk : S.card ≤ h ^ m) (hf : ∀ f ∈ S, f.degree < E.degree)
    {A : ℕ} (hA : 0 < A) (hslots : A + m * ((h - 1) * (E.natDegree - 1)) ≤ Fintype.card F) :
    Function.Injective (interpolate (A := A) hk (neighborhood E h m S)) := by
  classical
  let f (i : Fin S.card) := (S.equivFin.symm i).val
  have hi : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  have hd := matrix_regular hE hk hi (fun i ↦ hf _ (S.equivFin.symm i).property)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  let v (j : Fin S.card) := (c j).val
  have hv : mat E hk f *ᵥ v = 0 := by
    funext i
    let R := ∑ j, mat E hk f i j * v j
    change R = 0
    apply R.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := id) Function.injective_id
    · intro y
      let z := neighbor E h m (f i) y
      have hz : z ∈ neighborhood E h m S := mem_biUnion.mpr
        ⟨f i, (S.equivFin.symm i).property, mem_image.mpr ⟨y, mem_univ _, rfl⟩⟩
      have he := congrFun hc ⟨z, hz⟩
      change (∑ j, term hk j z.2 * (c j).val.eval z.1) = 0 at he
      simpa only [R, mat, of_apply, v, term, eval_finsetSum, eval_mul, eval_prod, eval_pow,
        id_eq, z, neighbor] using he
    · have hdeg : R.natDegree ≤ m * ((h - 1) * (E.natDegree - 1)) + (A - 1) := by
        apply natDegree_sum_le_of_forall_le
        intro j _
        apply natDegree_mul_le.trans (Nat.add_le_add (term_degree hm hE hk _ _) ?_)
        by_cases hz : v j = 0
        · simp [hz]
        · exact Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt hz).mpr
            (mem_degreeLT.mp (c j).property))
      omega
  have hzero := mulVec_injective_of_det_ne_zero hd (hv.trans (mulVec_zero _).symm)
  exact funext fun j ↦ Subtype.ext (congrFun hzero j)

/-- **PV vertex expansion for every size up to the digit-box limit.** Let a finite field of
size $q$ with decidable equality carry a monic irreducible polynomial $E$ of degree $n$.
Choose natural $h,m$ and a set of $K≤h^m$ distinct messages of degree below $n$. Every
message has exactly $q$ distinct neighbors. Their union has size at least
$K\max(0,q-nmh)$; in fact the loss per message is at most
$m\max(0,h-1)\max(0,n-1)$. No restriction to $K=h^m$ is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.4, Theorem 5.34 and proof, pp. 156–157: the book proves q−nmh expansion for all K≤h^m,
restricting to the first K monomials for smaller sets. Here a determinant reducing to
Vandermonde gives the sharper loss m(h−1)(n−1) with clipped natural differences and recovers
max(0,q−nmh). -/
public theorem expansion [Fintype F] [DecidableEq F] {E : F[X]} (hm : E.Monic) (hE : Irreducible E)
    (h m : ℕ) (S : Finset F[X]) (hk : S.card ≤ h ^ m) (hf : ∀ f ∈ S, f.degree < E.degree) :
    let q := Fintype.card F
    let n := E.natDegree
    let T := neighborhood E h m S
    (∀ f : F[X], (univ.image (neighbor E h m f)).card = q) ∧
      S.card * (q - m * ((h - 1) * (n - 1))) ≤ T.card ∧
      S.card * (q - n * m * h) ≤ T.card := by
  intro q n T
  let loss := m * ((h - 1) * (n - 1))
  have hbound : S.card * (q - loss) ≤ T.card := by
    by_cases hpos : 0 < q - loss
    · have hi := eval_injective hm hE S hk hf hpos (show q - loss + loss ≤ q by omega)
      have hdim := LinearMap.finrank_le_finrank_of_injective hi
      rw [finrank_pi_fintype, finrank_fintype_fun_eq_card] at hdim
      simpa only [finrank_eq_card_basis (degreeLT.basis F _), Fintype.card_fin, sum_const,
        card_univ, Nat.nsmul_eq_mul, Fintype.card_coe] using hdim
    · simp [Nat.eq_zero_of_not_pos hpos]
  have hle : loss ≤ n * m * h := calc
    _ ≤ m * (h * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))
    _ = _ := by ring
  refine ⟨fun f ↦ (card_image_of_injective _ (fun _ _ he ↦ congrArg Prod.fst he)).trans card_univ,
    hbound, (Nat.mul_le_mul_left S.card (Nat.sub_le_sub_left hle q)).trans hbound⟩

/-- **PV graph on field-coordinate vectors.** For a modulus $E$ of degree $n$, use the
$n$ entries of a left vertex as coefficients of its message polynomial in ascending power
order. At label $y$ the right vertex consists of $y$ and $m$ correlated evaluations with
power $h$. For a nonmonic modulus we use its monic associate, which generates the same ideal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.4, Equation (5.9), pp. 155–156: the source writes left vectors as degree-<n field polynomials
and retains the label among the m+1 output coordinates. Here the coefficient order is explicit
and a nonmonic modulus is replaced by its monic associate. -/
@[expose] public noncomputable def graph [DecidableEq F] (E : F[X]) (h m : ℕ)
    (v : Fin E.natDegree → F) (y : F) : F × (Fin m → F) :=
  neighbor (normalize E) h m ((degreeLTEquiv F E.natDegree).symm v).val y

/-- **Graph parameters for arbitrary irreducible modulus.** In a field of order $q$, let $E$
be any irreducible polynomial of degree $n$. For power $h$ and width $m$, the graph has
$q^n$ left vertices, $q^{m+1}$ right vertices, and $q$ distinct neighbors per left vertex.
Every set of $K≤h^m$ left vertices reaches at least $K\max(0,q-nmh)$ right vertices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.4, Equation (5.9) and Theorem 5.34, pp. 155–157: the graph has qⁿ inputs, q^(m+1) possible
outputs and factor q−nmh through size h^m. Here this is proved for coefficient vectors and
arbitrary degree-n irreducible moduli, with q distinct neighbors per row and the lower factor
clipped at zero. -/
public theorem graph_expansion [Fintype F] [DecidableEq F] {E : F[X]} (hE : Irreducible E)
    (h m : ℕ) (S : Finset (Fin E.natDegree → F)) (hk : S.card ≤ h ^ m) :
    let q := Fintype.card F
    Fintype.card (Fin E.natDegree → F) = q ^ E.natDegree ∧
      Fintype.card (F × (Fin m → F)) = q ^ (m + 1) ∧
      (∀ v, (univ.image (graph E h m v)).card = q) ∧
      S.card * (q - E.natDegree * m * h) ≤ (S.biUnion fun v ↦ univ.image (graph E h m v)).card := by
  intro q
  let poly (v : Fin E.natDegree → F) := ((degreeLTEquiv F E.natDegree).symm v).val
  have hi : Function.Injective poly := Subtype.val_injective.comp (degreeLTEquiv F _).symm.injective
  have hcard := card_image_of_injective S hi
  have hp := expansion (monic_normalize hE.ne_zero) (irreducible_normalize_iff.mpr hE) h m
    (S.image poly) (hcard ▸ hk) (by
      rintro _ hf
      obtain ⟨v, _, rfl⟩ := mem_image.mp hf
      rw [degree_normalize, degree_eq_natDegree hE.ne_zero]
      exact mem_degreeLT.mp ((degreeLTEquiv F E.natDegree).symm v).property)
  refine ⟨by simp [q], by simp [q, pow_succ'], fun v ↦ hp.1 (poly v), ?_⟩
  change S.card * (Fintype.card F - E.natDegree * m * h) ≤
    (S.biUnion fun v ↦ univ.image (neighbor (normalize E) h m (poly v))).card
  simpa only [hcard, natDegree_normalize, neighborhood, image_biUnion] using hp.2.2

end Cslib.CodingTheory.PVExpansion
