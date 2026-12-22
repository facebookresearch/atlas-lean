/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib

/-! # Separating lists in the Berlekamp algebra -/
namespace MetaMathlibExt
namespace BerlekampLists
noncomputable section
open Finset Polynomial
private variable {K : Type*} [Field K] {I : Type*} [Fintype I]

private abbrev Q (f : K[X]) :=
  AdjoinRoot f

omit [Fintype I] in
private lemma pw (f : I → K[X]) (M : ∀ i, (f i).Monic) (H : ∀ i, Irreducible (f i))
    (J : Function.Injective f) : Pairwise (Function.onFun IsCoprime f) := by
  intro i j N;
  apply (H i).coprime_iff_not_dvd.mpr; intro D;
  exact
    N (J (Polynomial.eq_of_monic_of_associated (M i) (M j) ((H i).associated_of_dvd (H j) D)))

private def crt (f : I → K[X]) (P : Pairwise (Function.onFun IsCoprime f)) :
    Q (∏ i, f i) ≃+* ((i : I) → Q (f i)) := by
  classical
  let J (i : I) : Ideal K[X] := Ideal.span {f i};
  have W : Pairwise (Function.onFun IsCoprime J) := fun i j N ↦
    (Ideal.isCoprime_span_singleton_iff ..).mpr (P N)
  have E : Ideal.span {∏ i, f i} = ⨅ i, J i := by
    ext x; rw [Ideal.mem_span_singleton, Ideal.mem_iInf]; constructor
    · intro D i; exact Ideal.mem_span_singleton.mpr ((dvd_prod_of_mem f (mem_univ i)).trans D)
    · intro D; apply Finset.prod_dvd_of_coprime
      · exact fun i _ j _ h ↦ P h
      · exact fun i _ ↦ Ideal.mem_span_singleton.mp (D i)
  exact (Ideal.quotEquivOfEq E).trans (Ideal.quotientInfRingEquivPiQuotient J W)

private lemma crtMk (f : I → K[X]) (P : Pairwise (Function.onFun IsCoprime f)) (g : K[X])
    (i : I) : crt f P (AdjoinRoot.mk _ g) i = AdjoinRoot.mk (f i) g :=
  rfl

private lemma qcard [Fintype K] {f : K[X]} (M : f.Monic) :
    Nat.card (Q f) = Fintype.card K ^ f.natDegree := by
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux' M).equivFun.toEquiv, Nat.card_fun,
    Nat.card_fin, Nat.card_eq_fintype_card]

private lemma scalar [Fintype K] {E : Type*} [Field E] [Algebra K E] (x : E)
    (H : x ^ Fintype.card K = x) : ∃ a : K, algebraMap K E a = x := by
  classical
  let q := Fintype.card K; change x ^ q = x at H; let f : K[X] := X ^ q - X;
  have N : 1 < q := Fintype.one_lt_card;
  have rootsF : f.roots = univ.val := FiniteField.roots_X_pow_card_sub_X K;
  have S : f.Splits := by rw [splits_iff_card_roots, rootsF, natDegree_X_pow_sub_X N]; rfl
  have mon : f.Monic := by
    dsimp [f];
    apply Polynomial.Monic.sub_of_left (Polynomial.monic_X.pow q);
    rw [degree_X_pow, degree_X]; exact_mod_cast N
  have P : f = ∏ a : K, (X - C a) := by rw [S.eq_prod_roots_of_monic mon, rootsF]; rfl
  have W := congrArg (aeval x) P; change aeval x (X ^ q - X) = _ at W;
  simp only [map_sub, map_pow, aeval_X, map_prod, aeval_C, H, sub_self] at W;
  obtain ⟨a, _, A⟩ := prod_eq_zero_iff.mp W.symm; exact ⟨a, (sub_eq_zero.mp A).symm⟩

private abbrev Fix [Fintype K] (g : K[X]) :=
  { x : Q g // x ^ Fintype.card K = x }

private def en [Fintype K] (f : I → K[X]) (P : Pairwise (Function.onFun IsCoprime f))
    (c : I → K) : Fix (∏ i, f i) :=
  let e := crt f P;
  let y (i : I) : Q (f i) := AdjoinRoot.of _ (c i);
  ⟨e.symm y, by
    apply e.injective; rw [map_pow, e.apply_symm_apply]; funext i;
    change ((AdjoinRoot.of _ (c i)) ^ Fintype.card K) = _;
    rw [← map_pow, FiniteField.pow_card]⟩

private lemma coords [Fintype K] (f : I → K[X]) (P : Pairwise (Function.onFun IsCoprime f))
    (H : ∀ i, Irreducible (f i)) : Function.Bijective (en f P) := by
  let ir (i : I) : Fact (Irreducible (f i)) := ⟨H i⟩;
  have fi (i : I) : Function.Injective (AdjoinRoot.of (f i)) := by
    rw [← AdjoinRoot.algebraMap_eq]; exact (algebraMap K (Q (f i))).injective
  constructor
  · intro c d V; have W := congrArg (fun x : Fix (∏ i, f i) ↦ crt f P x.val) V; funext i;
    apply fi i;
    exact
      congrFun
        (by simpa only [en, RingEquiv.apply_symm_apply] using W :
          (fun j ↦ AdjoinRoot.of _ (c j)) = (fun j ↦ AdjoinRoot.of _ (d j)))
        i
  · rintro ⟨z, Z⟩; let v := crt f P z;
    have B (i : I) : ∃ c : K, AdjoinRoot.of _ c = v i := by
      apply scalar;
      have X := congrArg (crt f P) Z; rw [map_pow] at X; exact congrFun X i
    choose c C using B; use c; apply Subtype.ext; apply (crt f P).injective;
    change crt f P ((crt f P).symm _) = v; rw [RingEquiv.apply_symm_apply]; exact funext C

private def coord [Fintype K] (f : I → K[X]) (P : Pairwise (Function.onFun IsCoprime f))
    (H : ∀ i, Irreducible (f i)) : Fix (∏ i, f i) ≃ (I → K) :=
  (Equiv.ofBijective (en f P) (coords f P H)).symm

private lemma component [Fintype K] (f : I → K[X]) (P : Pairwise (Function.onFun IsCoprime f))
    (H : ∀ i, Irreducible (f i)) (z : Fix (∏ i, f i)) (i : I) :
    crt f P z.val i = AdjoinRoot.of _ (coord f P H z i) := by
  let e := coord f P H;
  have V := congrArg (fun w : Fix (∏ i, f i) ↦ crt f P w.val i) (e.symm_apply_apply z);
  change crt f P ((crt f P).symm _) i = _ at V; rw [RingEquiv.apply_symm_apply] at V;
  exact V.symm

private lemma cuts [Fintype K] [DecidableEq K] (f : I → K[X]) (M : ∀ i, (f i).Monic)
    (H : ∀ i, Irreducible (f i)) (J : Function.Injective f) (z : Fix (∏ i, f i)) (w : K[X])
    (W : AdjoinRoot.mk _ w = z.val) (L : Finset I) (a : K) :
    GCDMonoid.gcd (∏ i ∈ L, f i) (w - C a) =
      ∏ i ∈ L with coord f (pw f M H J) H z i = a, f i := by
  classical
  let p := pw f M H J; let pred (i : I) := coord f p H z i = a; let S := L.filter pred;
  let T := L.filter (fun i ↦ ¬pred i); let v := w - C a;
  let G := GCDMonoid.gcd (∏ i ∈ L, f i) v
  have D (i : I) : f i ∣ v ↔ pred i := by
    let ir : Fact (Irreducible (f i)) := ⟨H i⟩; have V := component f p H z i;
    rw [← W, crtMk] at V
    rw [← AdjoinRoot.mk_eq_zero]; unfold v;
    rw [map_sub, AdjoinRoot.mk_C, sub_eq_zero, V, ← AdjoinRoot.algebraMap_eq];
    exact (algebraMap K (Q (f i))).injective.eq_iff
  have L1 : (∏ i ∈ S, f i) ∣ v :=
    Finset.prod_dvd_of_coprime (fun i _ j _ N ↦ p N) (fun i K ↦ (D i).mpr (mem_filter.mp K).2)
  have L2 : IsCoprime (∏ i ∈ T, f i) v :=
    IsCoprime.prod_left
      (fun i K ↦ (H i).coprime_iff_not_dvd.mpr (mt (D i).mp (mem_filter.mp K).2))
  have R : (∏ i ∈ S, f i) * (∏ i ∈ T, f i) = ∏ i ∈ L, f i :=
    prod_filter_mul_prod_filter_not L pred f
  have X : IsCoprime G (∏ i ∈ T, f i) := by
    obtain ⟨c, d, E⟩ := L2;
    obtain ⟨u, U⟩ := gcd_dvd_right (∏ i ∈ L, f i) v;
    exact ⟨d * u, c, by change _ * G + _ = 1; rw [U] at E; linear_combination E⟩
  have W : G ∣ ∏ i ∈ S, f i := X.dvd_of_dvd_mul_right (R ▸ gcd_dvd_left ..)
  have V : (∏ i ∈ S, f i) ∣ G := dvd_gcd (R ▸ dvd_mul_right ..) L1
  exact
    (gcd_eq_normalize W V).trans ((monic_prod_of_monic S f fun i _ ↦ M i).normalize_eq_self)

private def partitionE {D I J : Type*} (c : I → J) (C : Function.Surjective c) :
    (J ↪ D) ≃ { w : I → D // ∀ i j, w i = w j ↔ c i = c j }
    where
  toFun a := ⟨a ∘ c, fun _ _ ↦ a.injective.eq_iff⟩
  invFun
    z :=
    ⟨fun j ↦ z.val (C j).choose, by
      intro a b H; have K := (z.prop _ _).mp H;
      simpa only [(C _).choose_spec] using K⟩
  left_inv a := by ext j; change a (c (C j).choose) = _; rw [(C j).choose_spec]
  right_inv
    z := by apply Subtype.ext; funext i; apply (z.prop _ _).mpr; exact (C _).choose_spec

private def lists {B I K : Type*} (c : B ≃ (I → K)) (k : ℕ) : (Fin k → B) ≃ (I → Fin k → K)
    where
  toFun w i j := c (w j) i
  invFun t j := c.symm (fun i ↦ t i j)
  left_inv w := by funext j; exact c.symm_apply_apply (w j)
  right_inv t := by funext i j; exact congrFun (c.apply_symm_apply (fun i ↦ t i j)) i

omit [Field K] [Fintype I] in
private lemma number {B : Type*} [Fintype K] (d : B ≃ (I → K)) (k s : ℕ) (c : I → Fin s)
    (C : Function.Surjective c) :
    Nat.card { w : Fin k → B // ∀ i j, (∀ l, d (w l) i = d (w l) j) ↔ c i = c j } =
      (Fintype.card K ^ k).descFactorial s := by
  classical
  let e :
    { w : Fin k → B // ∀ i j, (∀ l, d (w l) i = d (w l) j) ↔ c i = c j } ≃
      { w : I → Fin k → K // ∀ i j, w i = w j ↔ c i = c j } :=
    (lists d k).subtypeEquiv
      (by
        intro w; change (∀ i j, _) ↔ ∀ i j, ((fun l ↦ d (w l) i) = (fun l ↦ d (w l) j) ↔ _);
        simp only [funext_iff])
  rw [Nat.card_congr (e.trans (partitionE c C).symm), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end
end BerlekampLists
open BerlekampLists Finset Polynomial

/-- **Shortest separating lists in the Berlekamp algebra.**

Let a monic squarefree polynomial over a field of $q$ elements have $r$ distinct irreducible
factors. In the quotient, the elements fixed by the $q$th power correspond exactly to one
scalar per factor. A gcd with a representative minus a scalar keeps exactly the factors
with that coordinate, even when starting from a partial product. For a prescribed partition
into $s$ nonempty blocks, the number of ordered lists of length $k$ giving that partition
is the falling factorial of $q^k$ of length $s$. In particular, separation into singletons
is possible exactly when $r\le q^k$.

Source: Victor Shoup, [A Computational Introduction to Number Theory and Algebra](https://shoup.net/ntb/ntb-v2.pdf#page=562),
second edition, §20.6, Exercise 20.14, p. 544, asks for factorization from a separating set.
The partition census and minimum length are derived here. -/
public theorem shortest_separating_lists_in_the_berlekamp_algebra (K : Type*) [Field K]
    [Fintype K] [DecidableEq K] (r : ℕ) (f : Fin r → K[X]) (M : ∀ i, (f i).Monic)
    (H : ∀ i, Irreducible (f i)) (J : Function.Injective f) :
    let q := Fintype.card K;
    let h := ∏ i, f i;
    let B := { x : AdjoinRoot h // x ^ q = x }
    ∃ d : B ≃ (Fin r → K),
      (∀ z : B,
          ∀ w : K[X],
            AdjoinRoot.mk h w = z.val →
              ∀ (L : Finset (Fin r)) (a : K),
                GCDMonoid.gcd (∏ i ∈ L, f i) (w - C a) = ∏ i ∈ L with d z i = a, f i) ∧
        (∀ k s : ℕ,
            ∀ c : Fin r → Fin s,
              Function.Surjective c →
                Nat.card
                    { w : Fin k → B // ∀ i j, (∀ l, d (w l) i = d (w l) j) ↔ c i = c j } =
                  (q ^ k).descFactorial s) ∧
          ∀ k : ℕ,
            (∃ w : Fin k → B, Function.Injective (fun (i : Fin r) (l : Fin k) ↦ d (w l) i)) ↔
              r ≤ q ^ k := by
  intro q h B; let d := coord f (pw f M H J) H; refine ⟨d, cuts f M H J, number d, ?_⟩;
  intro k; let e := lists d k; constructor
  · rintro ⟨w, W⟩; have K := Fintype.card_le_of_injective (e w) W; simpa [q] using K
  · intro Y;
    obtain ⟨v⟩ : Nonempty (Fin r ↪ (Fin k → K)) :=
      Function.Embedding.nonempty_iff_card_le.mpr (by simpa [q] using Y);
    use e.symm v; change Function.Injective (e (e.symm _)); rw [e.apply_symm_apply];
    exact v.injective

end MetaMathlibExt
