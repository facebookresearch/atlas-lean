/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib

/-! # Generators of finite free algebras with separable residue algebra -/
namespace MetaMathlibExt
namespace UnramifiedProductGenerators
noncomputable section
open Polynomial Finset Algebra
private abbrev gen (K : Type*) {A : Type*} [CommRing K] [CommRing A] [Algebra K A] (a : A) :
    Prop :=
  Function.Surjective (aeval a : K[X] →ₐ[K] A)

private lemma genIff (K : Type*) {A : Type*} [CommRing K] [CommRing A] [Algebra K A] (a : A) :
    gen K a ↔ Algebra.adjoin K { a } = ⊤ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]

private lemma piEval {K ι : Type*} [Field K] {L : ι → Type*} [∀ i, Field (L i)]
    [∀ i, Algebra K (L i)] (v : (i : ι) → L i) (f : K[X]) (i : ι) :
    aeval v f i = aeval (v i) f := by
  exact (aeval_algHom_apply (Pi.evalAlgHom K L i) v f).symm

private lemma genPi {K ι : Type*} [Field K] [Finite ι] {L : ι → Type*} [∀ i, Field (L i)]
    [∀ i, Algebra K (L i)] [∀ i, Finite (L i)] (v : (i : ι) → L i) :
    gen K v ↔ (∀ i, gen K (v i)) ∧ Function.Injective (fun i ↦ minpoly K (v i)) := by
  classical
  let ft : Fintype ι := Fintype.ofFinite _
  constructor
  · intro G; constructor
    · intro i a; obtain ⟨f, H⟩ := G (Pi.single i a);
      exact ⟨f, by rw [← piEval, H, Pi.single_eq_same]⟩
    · intro i j H; by_contra N; obtain ⟨f, h⟩ := G (Pi.single j 1);
      have A : aeval (v i) f = 0 := by rw [← piEval, h, Pi.single_eq_of_ne N]
      have B : aeval (v j) f = 1 := by rw [← piEval, h, Pi.single_eq_same]
      have D := minpoly.dvd K (v i) A; change minpoly K (v i) = minpoly K (v j) at H;
      rw [H] at D; obtain ⟨g, E⟩ := D; rw [E, map_mul, minpoly.aeval, zero_mul] at B;
      exact zero_ne_one B
  · rintro ⟨G, H⟩ w; let f (i : ι) : K[X] := ∏ j ∈ univ.erase i, minpoly K (v j);
    have nz (i : ι) : aeval (v i) (f i) ≠ 0 := by
      dsimp [f]; rw [map_prod];
      apply prod_ne_zero_iff.mpr; intro j J E;
      have T :=
        minpoly.eq_of_irreducible_of_monic
          (minpoly.irreducible (IsIntegral.of_finite K (v j))) E
          (minpoly.monic (IsIntegral.of_finite K (v j)));
      exact (mem_erase.mp J).1 (H T)
    have zz (i j : ι) (N : i ≠ j) : aeval (v i) (f j) = 0 := by
      dsimp [f]; rw [map_prod];
      exact prod_eq_zero (mem_erase.mpr ⟨N, mem_univ i⟩) (minpoly.aeval K (v i))
    choose g hg using fun i ↦ G i (w i / aeval (v i) (f i)); use ∑ i, g i * f i; funext j;
    rw [piEval, map_sum, sum_eq_single j]; · rw [map_mul, hg, div_mul_cancel₀ _ (nz j)]
    · intro i _ N; rw [map_mul, zz j i N.symm, mul_zero]
    · simp

private abbrev polys (K : Type*) [Field K] (d : ℕ) :=
  { f : K[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = d }

private instance finitePolys (K : Type*) [Field K] [Finite K] (d : ℕ) : Finite (polys K d) :=
  Finite.of_injective
    (fun f ↦
      ((monicEquivDegreeLT d).trans (degreeLTEquiv K d).toEquiv)
        ⟨f.val, f.prop.1, f.prop.2.2⟩)
    (by
      intro f g h;
      exact
        Subtype.ext
          (congrArg (fun t : { p : K[X] // p.Monic ∧ p.natDegree = d } ↦ t.val)
            (((monicEquivDegreeLT d).trans (degreeLTEquiv K d).toEquiv).injective h)))

private lemma genDegree {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite L] (x : L) :
    gen K x ↔ (minpoly K x).natDegree = Module.finrank K L := by
  have H := IsIntegral.of_finite K x; rw [genIff];
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic H.isAlgebraic, ←
    IntermediateField.top_toSubalgebra, IntermediateField.toSubalgebra_inj];
  exact Field.primitive_element_iff_minpoly_natDegree_eq K x

private lemma rootsCard {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite L] {d : ℕ}
    (D : Module.finrank K L = d) (f : polys K d) :
    Nat.card { x : L // minpoly K x = f.val } = d := by
  classical
  let irr : Fact (Irreducible f.val) := ⟨f.prop.2.1⟩;
  have R : Module.finrank K (AdjoinRoot f.val) = d :=
    ((AdjoinRoot.powerBasis f.prop.2.1.ne_zero).finrank.trans
          (AdjoinRoot.powerBasis_dim ..)).trans
      f.prop.2.2
  let E : (AdjoinRoot f.val →ₐ[K] L) ≃ { x : L // minpoly K x = f.val } :=
    (AdjoinRoot.equiv L K f.val f.prop.2.1.ne_zero).trans
      ((Equiv.refl L).subtypeEquiv
        (fun x ↦
          by
          simp only [Polynomial.mem_aroots, Equiv.refl_apply];
          constructor;
          · intro h; exact (minpoly.eq_of_irreducible_of_monic f.prop.2.1 h.2 f.prop.1).symm
          intro h; exact ⟨f.prop.1.ne_zero, h ▸ minpoly.aeval K x⟩))
  rw [← Nat.card_congr E, FiniteField.natCard_algHom_of_finrank_dvd (by rw [R, D]), R]

private def localTuple {K L : Type*} [Field K] [Field L] [Algebra K L] (c : ℕ) :=
  { v : Fin c → L // (∀ i, gen K (v i)) ∧ Function.Injective (fun i ↦ minpoly K (v i)) }

private lemma tupleCount {K L : Type*} [Field K] [Field L] [Finite K] [Finite L] [Algebra K L]
    (c d : ℕ) (D : Module.finrank K L = d) :
    Nat.card (localTuple (K := K) (L := L) c) =
      d ^ c * (Nat.card (polys K d)).descFactorial c := by
  classical
  let A := Fin c ↪ polys K d;
  let B (a : A) (i : Fin c) := { x : L // minpoly K x = (a i).val };
  let e : localTuple (K := K) (L := L) c ≃ ((a : A) × ((i : Fin c) → B a i)) := by
    let f (v : localTuple (K := K) (L := L) c) : A :=
      ⟨fun i ↦
        ⟨minpoly K (v.val i), minpoly.monic (IsIntegral.of_finite ..),
          minpoly.irreducible (IsIntegral.of_finite ..),
          ((genDegree _).mp (v.prop.1 i)).trans D⟩,
        fun i j H ↦ v.prop.2 (congrArg Subtype.val H)⟩
    let g (a : A) (v : (i : Fin c) → B a i) : localTuple (K := K) (L := L) c :=
      ⟨fun i ↦ (v i).val, fun i ↦
        (genDegree _).mpr
          ((congrArg natDegree (v i).prop).trans ((a i).prop.2.2.trans D.symm)),
        fun i j h ↦ a.injective (Subtype.ext ((v i).prop.symm.trans (h.trans (v j).prop)))⟩
    let h (v : localTuple (K := K) (L := L) c) : ((a : A) × ((i : Fin c) → B a i)) :=
      ⟨f v, fun i ↦ ⟨v.val i, rfl⟩⟩
    apply Equiv.ofBijective h; constructor
    · intro u v H; exact (congrArg (fun z : ((a : A) × ((i : Fin c) → B a i)) ↦ g z.1 z.2) H)
    · rintro ⟨a, v⟩; use g a v;
      have E : f (g a v) = a := by
        apply Function.Embedding.ext; intro i;
        exact Subtype.ext (v i).prop
      have same :
        ∀ (a b : A) (v : (i : Fin c) → B a i) (w : (i : Fin c) → B b i),
          a = b →
            (∀ i, (v i).val = (w i).val) →
              (⟨a, v⟩ : ((j : A) × ((i : Fin c) → B j i))) = ⟨b, w⟩ :=
        by rintro a _ v w rfl W; congr 1; funext i; exact Subtype.ext (W i)
      exact same _ _ _ _ E (fun _ ↦ rfl)
  let ft : Fintype (polys K d) := Fintype.ofFinite _;
  let fa : Fintype A := Fintype.ofFinite _; rw [Nat.card_congr e, Nat.card_sigma];
  have U (a : A) : Nat.card ((i : Fin c) → B a i) = d ^ c := by
    rw [Nat.card_pi];
    simp_rw [show ∀ i : Fin c, Nat.card (B a i) = d from fun i ↦ rootsCard D (a i)]; simp
  simp_rw [U];
  rw [sum_const, card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin]

private abbrev IX {ι : Type*} (r : ι → ℕ) :=
  (i : ι) × Fin (r i)

private abbrev fiber {ι : Type*} (r : ι → ℕ) (L : ι → Type*) :=
  (j : IX r) → L j.1

private lemma residueCount {K ι : Type*} [Field K] [Finite K] [Fintype ι] (r d : ι → ℕ)
    (inj : Function.Injective d) (L : ι → Type*) [∀ i, Field (L i)] [∀ i, Finite (L i)]
    [∀ i, Algebra K (L i)] (D : ∀ i, Module.finrank K (L i) = d i) :
    Nat.card { v : fiber r L // gen K v } =
      ∏ i, (d i) ^ (r i) * (Nat.card (polys K (d i))).descFactorial (r i) := by
  classical
  let E : { v : fiber r L // gen K v } ≃ ((i : ι) → localTuple (K := K) (L := L i) (r i)) := by
    let f (v : { v : fiber r L // gen K v }) (i : ι) : localTuple (K := K) (L := L i) (r i) :=
      by
      have H := (genPi v.val).mp v.prop;
      exact
        ⟨fun j ↦ v.val ⟨i, j⟩, fun j ↦ H.1 ⟨i, j⟩, fun a b h ↦
          Sigma.mk.inj_iff.mp
                (H.2
                  (show minpoly K (v.val ⟨i, a⟩) = minpoly K (v.val ⟨i, b⟩) from
                    h)) |>.2 |>.eq⟩
    let g (v : (i : ι) → localTuple (K := K) (L := L i) (r i)) :
      { v : fiber r L // gen K v } := by
      refine ⟨fun j ↦ (v j.1).val j.2, (genPi _).mpr ⟨fun j ↦ (v j.1).prop.1 j.2, ?_⟩⟩;
      rintro ⟨i, a⟩ ⟨j, b⟩ h;
      have de : d i = d j :=
        (((genDegree _).mp ((v i).prop.1 a)).trans (D i)).symm.trans
          ((congrArg natDegree h).trans (((genDegree _).mp ((v j).prop.1 b)).trans (D j)));
      have ij := inj de; subst j; have ab : a = b := (v i).prop.2 h; subst b; rfl
    exact ⟨f, g, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr E, Nat.card_pi]; apply prod_congr rfl; intro i _;
  exact tupleCount _ _ (D i)

private lemma compatible {p e : ℕ} (E : 0 < e) [Fact p.Prime] {A B : Type*} [CommRing A]
    [CommRing B] [Algebra (ZMod (p ^ e)) A] [Algebra (ZMod p) B] (φ : A →+* B) (a : A)
    (f : (ZMod (p ^ e))[X]) :
    let θ := ZMod.castHom (dvd_pow_self p E.ne') (ZMod p);
    φ (aeval a f) = aeval (φ a) (f.map θ) :=
  by
  intro θ;
  have C : (φ.comp (algebraMap (ZMod (p ^ e)) A)) = (algebraMap (ZMod p) B).comp θ :=
    Subsingleton.elim ..;
  simp only [aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, C]

private lemma liftCriterion {p e : ℕ} (E : 0 < e) [Fact p.Prime] {A B : Type*} [CommRing A]
    [CommRing B] [Algebra (ZMod (p ^ e)) A] [Algebra (ZMod p) B] (φ : A →+* B)
    (sur : Function.Surjective φ) (ker : ∀ a : A, φ a = 0 ↔ (p : A) ∣ a) (a : A) :
    gen (ZMod (p ^ e)) a ↔ gen (ZMod p) (φ a) := by
  let R := ZMod (p ^ e); let K := ZMod p;
  let θ := ZMod.castHom (dvd_pow_self p E.ne') (ZMod p);
  have eq (f : R[X]) : φ (aeval a f) = aeval (φ a) (f.map θ) := compatible E φ a f
  constructor
  · intro H x; obtain ⟨x, rfl⟩ := sur x; obtain ⟨f, rfl⟩ := H x; exact ⟨f.map θ, (eq f).symm⟩
  · intro H; let S := Algebra.adjoin R { a };
    have θs : Function.Surjective θ := by
      intro z; use (z.val : R);
      rw [map_natCast, ZMod.natCast_zmod_val]
    have oneStep (x : A) : ∃ u ∈ S, ∃ v : A, x = u + (p : A) * v := by
      obtain ⟨g, G⟩ := H (φ x); obtain ⟨f, rfl⟩ := Polynomial.map_surjective θ θs g;
      have Z : φ (x - aeval a f) = 0 := by rw [map_sub, eq, G, sub_self]
      obtain ⟨v, V⟩ := (ker _).mp Z; use aeval a f; constructor;
      · dsimp only [S]; rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨f, rfl⟩
      exact ⟨v, by linear_combination V⟩
    have expand (k : ℕ) (x : A) : ∃ u ∈ S, ∃ v : A, x = u + (p : A) ^ k * v := by
      induction k generalizing x with
      | zero => exact ⟨0, S.zero_mem, x, by simp⟩
      | succ k ih =>
        obtain ⟨s, Ss, v, V⟩ := oneStep x; obtain ⟨t, T, w, W⟩ := ih v
        use s + (p : A) * t, S.add_mem Ss (S.mul_mem (S.natCast_mem _) T), w;
        rw [V, W, pow_succ]; ring
    have nil : (p : A) ^ e = 0 := by
      have Q : ((p : ZMod (p ^ e)) ^ e) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      simpa using congrArg (algebraMap (ZMod (p ^ e)) A) Q
    apply (genIff R a).mpr; apply top_unique; intro x _; obtain ⟨s, Ss, v, V⟩ := expand e x;
    rw [V, nil, zero_mul, add_zero]; exact Ss

private lemma preimage {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (sur : Function.Surjective φ) (P : B → Prop) :
    Nat.card { a : A // P (φ a) } =
      Nat.card { a : A // φ a = 0 } * Nat.card { b : B // P b } := by
  classical choose r H using sur;
  let e : { a : A // P (φ a) } ≃ { a : A // φ a = 0 } × { b : B // P b } :=
    ⟨fun a ↦ (⟨a.val - r (φ a.val), by rw [map_sub, H, sub_self]⟩, ⟨φ a.val, a.prop⟩), fun x ↦
      ⟨x.1.val + r x.2.val, by rw [map_add, x.1.prop, H, zero_add]; exact x.2.prop⟩, fun _ ↦
      Subtype.ext (sub_add_cancel ..), by
      rintro ⟨⟨a, A⟩, ⟨b, B⟩⟩;
      apply Prod.ext <;> apply Subtype.ext <;> simp [A, H]⟩;
  rw [Nat.card_congr e, Nat.card_prod]

private lemma fiberSize {p e N : ℕ} (E : 0 < e) [fp : Fact p.Prime] {A B : Type*} [CommRing A]
    [CommRing B] [Algebra (ZMod (p ^ e)) A] (b : Module.Basis (Fin N) (ZMod (p ^ e)) A)
    (φ : A →+* B) (sur : Function.Surjective φ) (C : Nat.card B = p ^ N) :
    Nat.card { a : A // φ a = 0 } = p ^ ((e - 1) * N) := by
  have CA : Nat.card A = p ^ (e * N) := by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod, pow_mul]
  have T := preimage φ sur (fun _ ↦ True);
  have ua : Nat.card { x : A // True } = Nat.card A :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ ↦ trivial));
  have ub : Nat.card { x : B // True } = Nat.card B :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ ↦ trivial));
  change
    Nat.card { x : A // True } =
      Nat.card { a : A // φ a = 0 } * Nat.card { x : B // True } at T
  rw [ua, ub, CA, C] at T; apply Nat.eq_of_mul_eq_mul_right (pow_pos fp.out.pos N);
  rw [← T, ← pow_add]; congr 1; have I : e = e - 1 + 1 := by omega
  nlinarith [congrArg (fun k : ℕ ↦ k * N) I]

private lemma cardResidue {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] (r d : ι → ℕ)
    (L : ι → Type*) [∀ i, Field (L i)] [∀ i, Finite (L i)] [∀ i, Algebra (ZMod p) (L i)]
    (D : ∀ i, Module.finrank (ZMod p) (L i) = d i) :
    Nat.card (fiber r L) = p ^ (∑ i, r i * d i) := by
  unfold fiber;
  rw [Nat.card_pi, Fintype.prod_sigma];
  have C (i : ι) : Nat.card (L i) = p ^ (d i) :=
    (FiniteField.pow_finrank_eq_natCard p (L i)).symm.trans (congrArg (p ^ ·) (D i));
  simp_rw [C]; simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul];
  rw [Finset.prod_pow_eq_pow_sum]; congr 1; apply sum_congr rfl; intro i _; exact mul_comm ..

end
end UnramifiedProductGenerators
open UnramifiedProductGenerators Algebra Polynomial Finset

/-- **Counting generators of unramified product algebras modulo prime powers.**

Let $p$ be prime, $e\ge1$, and let $A$ be a finite free commutative algebra of positive
rank $D$ over $R=\mathbb Z/p^e$. Suppose reduction modulo $pA$ identifies the residue
algebra with a product of $r_d$ copies of the field of $p^d$ elements for each of finitely
many distinct degrees $d$. Write $I_p(d)$ for the number of monic irreducible polynomials
of degree $d$ over the prime field. An element generates $A$ precisely when each residue
coordinate generates its field and the coordinate minimal polynomials are pairwise distinct.
The number of generators is $p^{(e-1)D}\prod_d d^{r_d}(I_p(d))_{\underline{r_d}}$, where
the falling factorial is zero if $r_d>I_p(d)$. Every lift of a generating residue element qualifies.

Source: H. W. Lenstra, [Galois theory for schemes](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1985b/GSchemes.pdf#page=25),
electronic third edition (2008), §2.7, pp. 21–22, describes finite separable algebras
over a field. The comparison for prime-power residue rings is posed in Exercise 6.33,
p. 98. The special fiber is an explicit hypothesis here; the enumeration is derived. -/
public theorem counting_generators_of_unramified_product_algebras {p e : ℕ} [Fact p.Prime]
    (E : 0 < e) {ι : Type*} [Fintype ι] (r d : ι → ℕ) (distinct : Function.Injective d)
    (L : ι → Type*) [∀ i, Field (L i)] [∀ i, Finite (L i)] [∀ i, Algebra (ZMod p) (L i)]
    (degrees : ∀ i, Module.finrank (ZMod p) (L i) = d i) (A : Type*) [CommRing A]
    [Algebra (ZMod (p ^ e)) A] (basis : Module.Basis (Fin (∑ i, r i * d i)) (ZMod (p ^ e)) A)
    (fiberEquiv :
      (A ⧸ Ideal.span ({(p : A)} : Set A)) ≃+* ((j : (i : ι) × Fin (r i)) → L j.1)) :
    let φ := fiberEquiv.toRingHom.comp (Ideal.Quotient.mk (Ideal.span ({(p : A)} : Set A)))
    let I (i : ι) :=
      Nat.card { f : (ZMod p)[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = d i }
    (∀ a : A,
        Algebra.adjoin (ZMod (p ^ e)) { a } = ⊤ ↔
          (∀ j, Algebra.adjoin (ZMod p) {(φ a) j} = ⊤) ∧
            Function.Injective (fun j ↦ minpoly (ZMod p) ((φ a) j))) ∧
      Nat.card { a : A // Algebra.adjoin (ZMod (p ^ e)) { a } = ⊤ } =
        p ^ ((e - 1) * (∑ i, r i * d i)) * (∏ i, (d i) ^ (r i) * (I i).descFactorial (r i)) := by
  classical
  intro φ I; let K := ZMod p; let R := ZMod (p ^ e); let B := fiber r L;
  have sur : Function.Surjective φ := fiberEquiv.surjective.comp Ideal.Quotient.mk_surjective
  have ker (a : A) : φ a = 0 ↔ (p : A) ∣ a := by
    change fiberEquiv (Ideal.Quotient.mk _ a) = 0 ↔ _;
    rw [map_eq_zero_iff _ fiberEquiv.injective, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have G (a : A) : gen R a ↔ gen K (φ a) := liftCriterion E φ sur ker a; constructor
  · intro a; rw [← genIff, G, genPi]; simp only [genIff, K]
  · let U : { a : A // Algebra.adjoin R { a } = ⊤ } ≃ { a : A // gen K (φ a) } :=
      (Equiv.refl A).subtypeEquiv (fun a ↦ (genIff R a).symm.trans (G a));
    rw [Nat.card_congr U, preimage φ sur, fiberSize E basis φ sur (cardResidue r d L degrees),
      residueCount r d distinct L degrees]

end MetaMathlibExt
