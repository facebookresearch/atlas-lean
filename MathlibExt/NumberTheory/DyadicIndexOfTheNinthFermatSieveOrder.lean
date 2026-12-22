/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # The index of a quintic power order in the ninth Fermat sieve -/

namespace MetaMathlibExt
open Polynomial Finset
private noncomputable abbrev f (R : Type*) [CommRing R] (z : ℤ) : R[X] :=
  X ^ 5 - C (z : R)

private theorem mon (R : Type*) [CommRing R] (z : ℤ) : (f R z).Monic :=
  monic_X_pow_sub_C _ (by decide)

private theorem deg (R : Type*) [CommRing R] [Nontrivial R] (z : ℤ) : (f R z).natDegree = 5 :=
  natDegree_X_pow_sub_C _

private instance primeNfsEleven : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private theorem irreduc (z : ℤ) (hz : z = 2 ∨ z = -8) : Irreducible (f ℚ z) := by
  have red : Irreducible (f (ZMod 11) z) := by
    apply irreducible_X_pow_sub_C_of_prime (by decide);
    rcases hz with rfl | rfl <;> decide +kernel
  have e (S : Type) [CommRing S] : (f ℤ z).map (algebraMap ℤ S) = f S z := by simp [f]
  have hi :=
    Polynomial.Monic.irreducible_of_irreducible_map (algebraMap ℤ (ZMod 11)) _ (mon ℤ z)
      (by rwa [e])
  have q := ((mon ℤ z).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi;
  rwa [e] at q

private abbrev O :=
  AdjoinRoot (f ℤ 2)

private abbrev K :=
  AdjoinRoot (f ℚ 2)

private instance irredNfsTwo : Fact (Irreducible (f ℚ 2)) :=
  ⟨irreduc 2 (Or.inl rfl)⟩

private noncomputable abbrev β : O :=
  AdjoinRoot.root _

private noncomputable abbrev γ : K :=
  AdjoinRoot.root _

private noncomputable abbrev α : O :=
  -β ^ 3

private noncomputable abbrev δ : K :=
  -γ ^ 3

private theorem rootrel (R : Type*) [CommRing R] (z : ℤ) :
    (AdjoinRoot.root (f R z)) ^ 5 = (z : AdjoinRoot (f R z)) := by
  have h := AdjoinRoot.mk_self (f := f R z);
  simpa [f, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] using h

private theorem rel {S : Type*} [CommRing S] {b : S} (h : b ^ 5 = 2) :
    (-b ^ 3) ^ 2 = 2 * b ∧
      (-b ^ 3) ^ 3 = -2 * b ^ 4 ∧ (-b ^ 3) ^ 4 = 4 * b ^ 2 ∧ (-b ^ 3) ^ 5 = -8 := by
  have e : b ^ 5 - 2 = 0 := sub_eq_zero.mpr h
  constructor; · linear_combination b * e
  constructor; · linear_combination -b ^ 4 * e
  constructor; · linear_combination (b ^ 7 + 2 * b ^ 2) * e
  linear_combination -(b ^ 10 + 2 * b ^ 5 + 4) * e

private noncomputable def writeP {S : Type*} [CommRing S] (b : S) (c : Fin 5 → ℤ) :=
  ∑ i : Fin 5, (c i : S) * b ^ i.val

private theorem member {S : Type*} [CommRing S] {b : S} {k : ℤ} (rel : b ^ 5 = (k : S))
    (x : S) : x ∈ Algebra.adjoin ℤ { b } ↔ ∃ c : Fin 5 → ℤ, writeP b c = x := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]; constructor
  · rintro ⟨p, rfl⟩
    let r := p %ₘ f ℤ k
    have hd : r.degree < (5 : ℕ) := by
      exact
        (degree_modByMonic_lt p (mon ℤ k)).trans_eq
          ((degree_eq_natDegree (mon ℤ k).ne_zero).trans (congrArg _ (deg ℤ k)))
    have eq : (aeval b) r = (aeval b) p := by
      have zero : (aeval b) (f ℤ k) = 0 := by simp [f, rel]
      rw [show r = p - f ℤ k * (p /ₘ f ℤ k) from modByMonic_eq_sub_mul_div _ _, map_sub,
        map_mul, zero, zero_mul, sub_zero]
    refine ⟨fun i ↦ r.coeff i, ?_⟩; change _ = (aeval b) p; rw [← eq]
    have expansion : (∑ i : Fin 5, monomial i (r.coeff i)) = r :=
      (sum_fin (monomial ·) (by simp) hd).trans (sum_monomial_eq _)
    have := congrArg (aeval b) expansion
    simpa only [writeP, map_sum, aeval_monomial, eq_intCast (algebraMap ℤ S)] using this
  · rintro ⟨c, rfl⟩; refine ⟨∑ i : Fin 5, C (c i) * X ^ i.val, ?_⟩; simp [writeP]

private noncomputable def coords (R : Type*) [CommRing R] [Nontrivial R] (z : ℤ) :
    AdjoinRoot (f R z) ≃ₗ[R] (Fin 5 → R) :=
  (((AdjoinRoot.powerBasis' (mon R z)).basis).reindex (finCongr (deg R z))).equivFun

private theorem repr_inv (R : Type*) [CommRing R] [Nontrivial R] (z : ℤ) (v : Fin 5 → R) :
    (coords R z).symm v =
      ∑ i : Fin 5, algebraMap R _ (v i) * (AdjoinRoot.root (f R z)) ^ i.val := by
  rw [coords, Module.Basis.equivFun_symm_apply]; apply sum_congr rfl; intro i _
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, Algebra.smul_def]; rfl

private theorem pack (c : Fin 5 → ℤ) : (coords ℤ 2).symm c = writeP β c := by
  simp [repr_inv, writeP]

private def transform (v : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![v 0, 2 * v 2, 4 * v 4, -v 1, -2 * v 3]

private theorem changeGen (v : Fin 5 → ℤ) : writeP α v = writeP β (transform v) := by
  obtain ⟨h2, h3, h4, _⟩ := rel (show β ^ 5 = 2 from rootrel ℤ 2)
  simp only [writeP, Fin.sum_univ_succ, Fin.isValue, Fin.val_zero, Fin.val_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change
    _ =
      (↑(v 0) * β ^ 0 +
        (↑(2 * v 2) * β ^ 1 + (↑(4 * v 4) * β ^ 2 + (↑(-v 1) * β ^ 3 + ↑(-2 * v 3) * β ^ 4))))
  change
    (↑(v 0) * α ^ 0 +
        (↑(v 1) * α ^ 1 + (↑(v 2) * α ^ 2 + (↑(v 3) * α ^ 3 + ↑(v 4) * α ^ 4)))) =
      _
  rw [h2, h3, h4]; push_cast; unfold α; ring

private noncomputable abbrev H : AddSubgroup O :=
  (Algebra.adjoin ℤ ({ α } : Set O)).toSubring.toAddSubgroup

private theorem criteria (c : Fin 5 → ℤ) : writeP β c ∈ H ↔ 2 ∣ c 1 ∧ 4 ∣ c 2 ∧ 2 ∣ c 4 := by
  refine
    (member (b := α) (k := -8)
          (by
            simpa only [Int.cast_neg, Int.cast_ofNat] using
              (rel (show β ^ 5 = 2 from rootrel ℤ 2)).2.2.2)
          (writeP β c)).trans
      ?_
  simp only [changeGen, ← pack, (coords ℤ 2).symm.injective.eq_iff]
  constructor
  · rintro ⟨v, rfl⟩;
    exact ⟨⟨v 2, rfl⟩, ⟨v 4, rfl⟩, ⟨-v 3, by change -2 * v 3 = 2 * (-v 3); ring⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩; refine ⟨![c 0, -c 3, u, -w, v], ?_⟩; funext i;
    fin_cases i <;> simp [transform, hu, hv, hw]

private abbrev T :=
  ZMod 2 × ZMod 2 × ZMod 4

private def residues : (Fin 5 → ℤ) →+ T
    where
  toFun c := ((c 1 : ZMod 2), (c 4 : ZMod 2), (c 2 : ZMod 4))
  map_zero' := by simp
  map_add' c v := by simp

private noncomputable def φ : O →+ T :=
  residues.comp (coords ℤ 2).toAddMonoidHom

private theorem onto : Function.Surjective φ := by
  rintro ⟨x, y, z⟩; obtain ⟨a, ha⟩ := ZMod.intCast_surjective x;
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective y; obtain ⟨c, hc⟩ := ZMod.intCast_surjective z
  refine ⟨(coords ℤ 2).symm ![0, a, c, 0, b], ?_⟩
  change residues ((coords ℤ 2) ((coords ℤ 2).symm ![0, a, c, 0, b])) = (x, y, z)
  rw [LinearEquiv.apply_symm_apply]; exact Prod.ext ha (Prod.ext hb hc)

private theorem ker : φ.ker = H := by
  ext x;
  obtain ⟨c, rfl⟩ : ∃ c : Fin 5 → ℤ, writeP β c = x :=
    (coords ℤ 2).symm.surjective x |>.imp (fun c h ↦ (pack c).symm.trans h)
  rw [criteria, AddMonoidHom.mem_ker, ← pack];
  change residues ((coords ℤ 2) ((coords ℤ 2).symm c)) = 0 ↔ _
  rw [LinearEquiv.apply_symm_apply];
  change ((c 1 : ZMod 2), (c 4 : ZMod 2), (c 2 : ZMod 4)) = (0, 0, 0) ↔ _
  simp only [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd]; tauto

private noncomputable def quotient : O ⧸ H ≃+ T :=
  ker ▸ QuotientAddGroup.quotientKerEquivOfSurjective φ onto

private theorem clears (k : ℤ) : (∀ x : O, (k : O) * x ∈ H) ↔ 4 ∣ k := by
  have mult (c : Fin 5 → ℤ) : (k : O) * writeP β c = writeP β (fun i ↦ k * c i) := by
    simp only [writeP, Finset.mul_sum, Int.cast_mul, mul_assoc]
  constructor
  · intro h; have e := h (writeP β ![0, 0, 1, 0, 0]); rw [mult, criteria] at e;
    simpa using e.2.1
  · intro hk x; obtain ⟨c, h⟩ := (coords ℤ 2).symm.surjective x;
    rw [← h, pack, mult, criteria]; obtain ⟨v, hv⟩ := hk; subst k;
    exact ⟨⟨2 * v * c 1, by ring⟩, ⟨v * c 2, by ring⟩, ⟨2 * v * c 4, by ring⟩⟩

private theorem betaK : γ ^ 5 = 2 :=
  rootrel ℚ 2

private theorem alphaK : δ ^ 5 = -8 :=
  (rel betaK).2.2.2

private theorem topQ : Algebra.adjoin ℚ ({ δ } : Set K) = ⊤ := by
  let S := Algebra.adjoin ℚ ({ δ } : Set K)
  have ha : δ ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hb : γ ∈ S := by
    have id : γ = algebraMap ℚ K (1 / 2) * δ ^ 2 := by rw [(rel betaK).1]; norm_num; ring
    rw [id]; exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem ha 2)
  exact
    top_unique
      (AdjoinRoot.adjoinRoot_eq_top (R := ℚ) (f := f ℚ 2) ▸ Algebra.adjoin_singleton_le hb :
        ⊤ ≤ S)

private theorem minA : minpoly ℚ δ = f ℚ (-8) := by
  symm; apply minpoly.eq_of_irreducible_of_monic (irreduc (-8) (Or.inr rfl)) _ (mon ℚ (-8))
  simp [f, alphaK]

private theorem fieldNorm (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K a - algebraMap ℚ K b * δ) = a ^ 5 + 8 * b ^ 5 := by
  have integral : IsIntegral ℚ δ := ⟨f ℚ (-8), mon ℚ (-8), by simp [f, alphaK]⟩
  let pb := PowerBasis.ofAdjoinEqTop integral topQ
  have gen : pb.gen = δ := PowerBasis.ofAdjoinEqTop_gen _ _
  have deg5 : pb.dim = 5 := pb.natDegree_minpoly.symm.trans (by rw [gen, minA, deg])
  let L := Algebra.leftMulMatrix pb.basis
  have lin (x : ℚ) : Algebra.norm ℚ (algebraMap ℚ K x - δ) = x ^ 5 + 8 := by
    have eq := Matrix.eval_charpoly (L δ) x
    have ch : (L δ).charpoly = f ℚ (-8) := by
      rw [← gen]
      exact (charpoly_leftMulMatrix pb).trans (gen ▸ minA)
    rw [ch] at eq;
    have sc : algebraMap ℚ (Matrix (Fin pb.dim) (Fin pb.dim) ℚ) x = Matrix.scalar _ x := by
      ext i j;
      simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [Algebra.norm_eq_matrix_det pb.basis]; change (L _).det = _;
    rw [map_sub, L.commutes, sc, ← eq]; simp [f]
  have normC (x : ℚ) : Algebra.norm ℚ (algebraMap ℚ K x) = x ^ 5 := by
    rw [Algebra.norm_algebraMap_of_basis pb.basis, Fintype.card_fin, deg5]
  by_cases hb : b = 0
  · subst b;
    simp only [map_zero, zero_mul, sub_zero, zero_pow (by decide : 5 ≠ 0), mul_zero,
      add_zero];
    exact normC a
  · have id :
      algebraMap ℚ K a - algebraMap ℚ K b * δ =
        algebraMap ℚ K b * (algebraMap ℚ K (a / b) - δ) :=
      by rw [mul_sub, ← map_mul, show b * (a / b) = a by field_simp]
    rw [id, map_mul, normC, lin]; field_simp

private noncomputable def intoField : O →+* K :=
  AdjoinRoot.lift (Int.castRingHom K) γ (by simp [f, betaK])

private theorem intoField_inj : Function.Injective intoField := by
  have liftB : intoField β = γ := AdjoinRoot.lift_root _
  have transport (c : Fin 5 → ℤ) :
    intoField ((coords ℤ 2).symm c) = (coords ℚ 2).symm (fun i ↦ (c i : ℚ)) := by
    rw [pack, repr_inv]; simp only [writeP, map_sum, map_mul, map_intCast, map_pow, liftB]
  intro x y h; obtain ⟨c, rfl⟩ := (coords ℤ 2).symm.surjective x;
  obtain ⟨v, rfl⟩ := (coords ℤ 2).symm.surjective y
  rw [transport, transport] at h; apply congrArg (coords ℤ 2).symm; funext i
  exact_mod_cast congrFun ((coords ℚ 2).symm.injective h) i

set_option exponentiation.threshold 1024

private abbrev N : ℕ :=
  2 ^ 512 + 1

private noncomputable def atFermat : O →+* ZMod N :=
  AdjoinRoot.lift (Int.castRingHom _) (2 ^ 205)
    (by simp only [f, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]; decide +kernel)

private theorem modvals : atFermat β = (2 : ZMod N) ^ 205 ∧ atFermat α = 2 ^ 103 := by
  have e : atFermat β = (2 : ZMod N) ^ 205 := AdjoinRoot.lift_root _
  refine ⟨e, ?_⟩; change atFermat (-β ^ 3) = _; rw [map_neg, map_pow, e]; decide +kernel

/-- **The dyadic index of the quintic order in the ninth Fermat sieve**

For $N=2^{512}+1$ put $m=2^{103}$. Then $m^5+8=8N$. Let $\beta^5=2$ and
$\alpha=-\beta^3$. The equality $\alpha^2=2\beta$ gives $\mathbb Q[\alpha]=\mathbb Q[\beta]$;
$X^5+8$ is irreducible over $\mathbb Q$. The basis $1,\alpha,\ldots,\alpha^4$ of the smaller
integral order is $1,-\beta^3,2\beta,-2\beta^4,4\beta^2$. In $\sum_{i=0}^4 c_i\beta^i$
its membership conditions are $2\mid c_1$, $4\mid c_2$, $2\mid c_4$. The additive quotient
is $\mathbb Z/2\oplus\mathbb Z/2\oplus\mathbb Z/4$, so the index is 16 and the least
positive integer taking the entire larger order into the smaller one is 4. Modulo $N$,
$\beta\mapsto2^{205}$ sends $\alpha$ to $m$. The field norm is
$\operatorname{Norm}(a-b\alpha)=a^5+8b^5$.

Source: Carl Pomerance, [A tale of two sieves](https://math.dartmouth.edu/~carlp/PDF/paper109.pdf#page=8),
pp. 1480–1481. The integral index and coordinates are deductions from the quintic
polynomial and evaluation map, not a claim about the full ring of integers. -/
public theorem dyadic_index_of_the_ninth_fermat_sieve_order :
    let f : ℤ[X] := X ^ 5 - C 2
    let g : ℚ[X] := X ^ 5 - C 2
    let O := AdjoinRoot f
    let K := AdjoinRoot g
    let b := AdjoinRoot.root f
    let a := -b ^ 3
    let t := AdjoinRoot.root g
    let h := -t ^ 3
    let H := (Algebra.adjoin ℤ ({ a } : Set O)).toSubring.toAddSubgroup
    let N : ℕ := 2 ^ 512 + 1
    (2 ^ 103 : ℕ) ^ 5 + 8 = 8 * N ∧
      Irreducible g ∧
        Irreducible (X ^ 5 + C (8 : ℚ)) ∧
          t ^ 5 = 2 ∧
            h ^ 5 = -8 ∧
              h ^ 2 = 2 * t ∧
                Algebra.adjoin ℚ ({ h } : Set K) = ⊤ ∧
                  (∃ e : O →+* K, Function.Injective e ∧ e b = t ∧ e a = h) ∧
                    (∀ c : Fin 5 → ℤ,
                        (∑ i : Fin 5, (c i : O) * b ^ i.val) ∈ H ↔
                          2 ∣ c 1 ∧ 4 ∣ c 2 ∧ 2 ∣ c 4) ∧
                      (∀ c : Fin 5 → ℤ,
                          (∑ i : Fin 5, (c i : O) * a ^ i.val) =
                            (c 0 : O) - (c 1 : O) * b ^ 3 + 2 * (c 2 : O) * b -
                                2 * (c 3 : O) * b ^ 4 +
                              4 * (c 4 : O) * b ^ 2) ∧
                        Nonempty ((O ⧸ H) ≃+ ZMod 2 × ZMod 2 × ZMod 4) ∧
                          H.index = 16 ∧
                            (∀ k : ℤ, (∀ x : O, (k : O) * x ∈ H) ↔ 4 ∣ k) ∧
                              (∃ e : O →+* ZMod N, e b = 2 ^ 205 ∧ e a = 2 ^ 103) ∧
                                ∀ x y : ℚ,
                                  Algebra.norm ℚ (algebraMap ℚ K x - algebraMap ℚ K y * h) =
                                    x ^ 5 + 8 * y ^ 5 := by
  intro f' g' o k b a t h G n
  have ir : Irreducible (X ^ 5 + C (8 : ℚ)) := by simpa [f] using irreduc (-8) (Or.inr rfl)
  refine
    ⟨by decide +kernel, irreduc 2 (Or.inl rfl), ir, betaK, alphaK, (rel betaK).1, topQ, ?_,
      criteria, ?_, ⟨quotient⟩, ?_, clears, ⟨atFermat, modvals⟩, fieldNorm⟩
  · have e : intoField β = γ := AdjoinRoot.lift_root _
    refine ⟨intoField, intoField_inj, e, ?_⟩
    change intoField (-β ^ 3) = -γ ^ 3
    rw [map_neg, map_pow, e]
  · intro c;
    change
      writeP α c =
        (c 0 : O) - (c 1 : O) * β ^ 3 + 2 * (c 2 : O) * β - 2 * (c 3 : O) * β ^ 4 +
          4 * (c 4 : O) * β ^ 2
    rw [changeGen]; simp [writeP, transform, Fin.sum_univ_succ]; ring
  · change H.index = 16; rw [AddSubgroup.index_eq_card, Nat.card_congr quotient.toEquiv];
    simp [T]

end MetaMathlibExt
