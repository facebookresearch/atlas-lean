/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HenselFactorizationUniqueness
public import MathlibExt.RingTheory.LocalRing.ResidueField.AdjoinRootLift
public import MathlibExt.RingTheory.LocalRing.ResidueField.DVRComplete
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# Integral splitting of cubic coefficient discs at five
-/

namespace Polynomial
open IsLocalRing Module
private instance fiveCubicPrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private abbrev k :=
  ZMod 5

private abbrev A :=
  ℤ_[5]

private noncomputable abbrev red : A →+* k :=
  PadicInt.toZMod

private noncomputable abbrev cubic (c : k) : k[X] :=
  X ^ 3 + X ^ 2 + X + C c

private noncomputable abbrev lin {R : Type*} [Ring R] (a : R) : R[X] :=
  X - C a

private noncomputable abbrev quad : k[X] :=
  X ^ 2 + C 2 * X + C 3

private lemma cases5 :
    cubic 1 = lin 2 * lin 3 * lin 4 ∧
      cubic 2 = lin 1 * quad ∧
        Irreducible quad ∧ Irreducible (cubic 3) ∧ Irreducible (cubic 4) := by
  have d (c : k) : (cubic c).natDegree = 3 := by unfold cubic; compute_degree!
  have q : quad.natDegree = 2 := by unfold quad; compute_degree!
  refine
    ⟨?_, ?_, irreducible_of_degree_le_three_of_not_isRoot (by rw [q]; decide) ?_,
      irreducible_of_degree_le_three_of_not_isRoot (by rw [d]; decide) ?_,
      irreducible_of_degree_le_three_of_not_isRoot (by rw [d]; decide) ?_⟩
  · have eq (a b c : k) :
      lin a * lin b * lin c =
        X ^ 3 + C (-(a + b + c)) * X ^ 2 + C (a * b + b * c + a * c) * X +
          C (-(a * b * c)) :=
      by simp only [lin, map_neg, map_add, map_mul]; ring
    rw [eq, show -(2 + 3 + 4 : k) = 1 by decide,
      show (2 * 3 + 3 * 4 + 2 * 4 : k) = 1 by decide,
      show -(2 * 3 * 4 : k) = 1 by
    decide]
    simp [cubic]
  · have eq :
      lin (1 : k) * quad =
        X ^ 3 + C (2 - 1 : k) * X ^ 2 + C (3 - 2 : k) * X + C (-3 : k) :=
      by simp only [lin, quad, map_neg, map_sub, map_one]; ring
    rw [eq, show (-3 : k) = 2 by decide]; norm_num [cubic]
  all_goals
    intro x
    simp only [IsRoot, quad, cubic, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    revert x; decide +kernel

private lemma etale {R : Type*} [CommRing R] (f : R[X]) (m : f.Monic) (s : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨x, y, h⟩ := s
  let P : StandardEtalePair R :=
    { f := f, monic_f := m, g := 1,
      cond := ⟨y, x, 0, by rw [pow_zero]; linear_combination h⟩ }
  let S := AdjoinRoot f; let a := AdjoinRoot.mk f (1 : R[X])
  have au : IsUnit a := by dsimp [a]; simp
  let E :=
    IsLocalization.atUnits S (Submonoid.powers a) (S := Localization.Away a)
      (by rintro _ ⟨n, rfl⟩; exact au.pow n)
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (E.symm.restrictScalars R))

private lemma liftAll {R F : Type*} [CommRing R] [Field F] (ρ : R →+* F)
    (surj : Function.Surjective ρ) [IsAdicComplete (RingHom.ker ρ) R] [IsLocalHom ρ]
    {n : ℕ} (f : R[X]) (mf : f.Monic) (gs : Fin n → F[X]) (mon : ∀ i, (gs i).Monic)
    (cop : Pairwise fun i j => IsCoprime (gs i) (gs j)) (prod : f.map ρ = ∏ i, gs i) :
    ∃ hs : Fin n → R[X], (∀ i, (hs i).Monic ∧ (hs i).map ρ = gs i) ∧ f = ∏ i, hs i := by
  classical
    induction n generalizing f with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at prod ⊢
    have h : f.natDegree = 0 := by rw [← mf.natDegree_map ρ, prod, natDegree_one]
    calc
      f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero h
      _ = 1 := by rw [← h, coeff_natDegree, mf.leadingCoeff, C_1]
  | succ n ih =>
    rw [Fin.prod_univ_succ] at prod
    have cp : IsCoprime (gs 0) (∏ j : Fin n, gs j.succ) :=
      IsCoprime.prod_right fun j _ => cop (Fin.succ_ne_zero j).symm
    obtain ⟨g, h, mg, mh, gh, rg, rh, _, _⟩ :=
      exists_monic_mul_eq_and_map_eq_of_isCoprime_of_isAdicComplete ρ surj mf (mon 0)
        (monic_prod_of_monic _ _ (fun i _ => mon i.succ)) cp prod
    obtain ⟨hs, mhs, eq⟩ :=
      ih h mh (fun j => gs j.succ) (fun j => mon j.succ)
        (fun _ _ n => cop (Fin.succ_injective _ |>.ne n)) rh
    refine ⟨Fin.cons g hs, Fin.cases ⟨mg, rg⟩ mhs, ?_⟩; rw [Fin.prod_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ, ← eq] using gh.symm

private lemma crt {R F : Type*} [CommRing R] [Field F] [Nontrivial R] {n : ℕ}
    (ρ : R →+* F) [IsLocalHom ρ] (f : R[X]) (hs : Fin n → R[X]) (m : ∀ i, (hs i).Monic)
    (eq : f = ∏ i, hs i)
    (cop : Pairwise fun i j => IsCoprime ((hs i).map ρ) ((hs j).map ρ)) :
    Nonempty (AdjoinRoot f ≃ₐ[R] (∀ i, AdjoinRoot (hs i))) := by
  classical
  let I (i : Fin n) := Ideal.span {hs i}
  have c : Pairwise fun i j => IsCoprime (hs i) (hs j) := fun i _ h =>
    (m i).isCoprime_of_isCoprime_map ρ (cop h)
  have e : Ideal.span { f } = ⨅ i, I i := eq ▸ (Ideal.iInf_span_singleton c).symm
  let E :=
    Ideal.quotientInfRingEquivPiQuotient I
      (fun i j n => (Ideal.isCoprime_span_singleton_iff ..).mpr (c n))
  exact
    ⟨(Ideal.quotientEquivAlgOfEq R e).trans
        (AlgEquiv.ofRingEquiv (f := E) (fun r => by ext i; rfl))⟩

private lemma splitList {F : Type*} [Field F] {g : F[X]} (m : g.Monic) (s : g.Separable)
    (spl : g.Splits) :
    ∃ a : Fin g.natDegree → F, Function.Injective a ∧ g = ∏ i, lin (a i) := by
  classical
  let S := g.roots.toFinset; have nd := nodup_roots s
  have size : Fintype.card S = g.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup nd,
      splits_iff_card_roots.mp spl]
  let E := Fintype.equivFinOfCardEq size
  refine ⟨fun i => (E.symm i).val, Subtype.val_injective.comp E.symm.injective, ?_⟩
  calc
    g = (g.roots.map lin).prod := spl.eq_prod_roots_of_monic m
    _ = ∏ a ∈ S, lin a := by
      rw [Finset.prod_eq_multiset_prod]
      simp only [S, Multiset.toFinset_val, nd.dedup]
    _ = ∏ i : S, lin i.val := (Finset.prod_subtype _ (fun _ => Iff.rfl) _)
    _ = _ := Fintype.prod_equiv E _ _ (fun i => by simp only [E.symm_apply_apply])

private lemma changeDegree {F : Type*} [Field F] [Algebra k F] [Finite F] (g : k[X])
    (m : g.Monic) (ir : Irreducible g) (small : g.natDegree ≤ 3)
    (dp : g.natDegree = 1 ∨ g.natDegree.Prime) :
    let d := g.natDegree
    let n := Nat.gcd d (finrank k F)
    ∃ b : Fin n → F[X],
      g.map (algebraMap k F) = ∏ i, b i ∧
        (∀ i, (b i).Monic ∧ Irreducible (b i) ∧ (b i).natDegree = d / n) ∧
          Pairwise fun i j => IsCoprime (b i) (b j) := by
  classical
  intro d n; let _flatCubicResidueIrreducible : Fact (Irreducible g) := ⟨ir⟩
  let L := AdjoinRoot g
  let P := AdjoinRoot.powerBasis m.ne_zero
  have rank : finrank k L = d := P.finrank.trans (AdjoinRoot.powerBasis_dim _)
  let φ := algebraMap k F; let p := g.map φ
  have deg : p.natDegree = d := m.natDegree_map φ
  by_cases dv : d ∣ finrank k F
  · obtain ⟨a⟩ :=
      FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := L) (L := F) (rank ▸ dv)
    have eq : minpoly k (a (AdjoinRoot.root g)) = g := by
      rw [minpoly.algHom_eq _ a.injective, AdjoinRoot.minpoly_root m.ne_zero,
        m.leadingCoeff, inv_one, C_1, mul_one]
    have sp : p.Splits := by
      change (g.map _).Splits; rw [← eq]
      exact Normal.splits inferInstance _
    obtain ⟨xs, inj, eq⟩ :=
      splitList (m.map φ) (PerfectField.separable_of_irreducible ir).map sp
    have nd : n = d := Nat.gcd_eq_left dv
    let E : Fin n ≃ Fin p.natDegree := finCongr (nd.trans deg.symm)
    refine
      ⟨fun i => lin (xs (E i)), eq.trans (Fintype.prod_equiv E _ _ (fun _ => rfl)).symm,
        fun i => ⟨monic_X_sub_C _, irreducible_X_sub_C _, ?_⟩, ?_⟩
    · rw [natDegree_X_sub_C, nd,
        Nat.div_self (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ir))]
    · intro i j neq; apply isCoprime_X_sub_C_of_isUnit_sub
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun z => neq (E.injective (inj z))))
  · have pr : d.Prime :=
      dp.resolve_left (fun a => dv (by change g.natDegree ∣ _; rw [a]; exact one_dvd _))
    have nd : n = 1 := (pr.coprime_iff_not_dvd.mpr dv).gcd_eq_one
    have ip : Irreducible p :=
      irreducible_of_degree_le_three_of_not_isRoot
        (Finset.mem_Icc.mpr
          ⟨deg ▸ natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ir),
            deg ▸ small⟩)
        (fun x h =>
          dv
            (by
              rw [← rank]; apply FiniteField.nonempty_algHom_iff_finrank_dvd.mp
              exact
                ⟨AdjoinRoot.liftAlgHom g (Algebra.ofId k F) x
                    (by change g.eval₂ φ x = 0; rw [← eval_map]; exact h)⟩))
    refine ⟨fun _ => p, ?_, fun _ => ⟨m.map φ, ip, by rw [deg, nd, Nat.div_one]⟩, ?_⟩
    · simp [nd, p, φ]
    · intro i j h
      exact (h (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))).elim

private lemma package {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Finite F] (ρ : R →+* F) (sur : Function.Surjective ρ) [IsLocalHom ρ]
    [IsAdicComplete (maximalIdeal R) R] {n : ℕ} (f : R[X]) (mf : f.Monic)
    (r : Fin n → F[X]) (rf : f.map ρ = ∏ i, r i) (mon : ∀ i, (r i).Monic)
    (ir : ∀ i, Irreducible (r i)) (cop : Pairwise fun i j => IsCoprime (r i) (r j)) :
    ∃ hs : Fin n → R[X],
      f = ∏ i, hs i ∧
        Nonempty (AdjoinRoot f ≃ₐ[R] (∀ i, AdjoinRoot (hs i))) ∧
          ∀ i,
            (hs i).Monic ∧
              (hs i).map ρ = r i ∧
                (hs i).natDegree = (r i).natDegree ∧
                  Irreducible (hs i) ∧
                    IsDomain (AdjoinRoot (hs i)) ∧
                      Algebra.Etale R (AdjoinRoot (hs i)) ∧
                        finrank R (AdjoinRoot (hs i)) = (r i).natDegree := by
  let _flatCubicKernelComplete : IsAdicComplete (RingHom.ker ρ) R :=
    (ker_eq_maximalIdeal ρ sur).symm ▸ inferInstance
  obtain ⟨hs, h, eq⟩ := liftAll ρ sur f mf r mon cop rf
  refine
    ⟨hs, eq,
      crt ρ f hs (fun i => (h i).1) eq
        (fun i j n => by
          change IsCoprime ((hs i).map ρ) ((hs j).map ρ)
          rw [(h i).2, (h j).2]; exact cop n),
      ?_⟩
  intro i; obtain ⟨m, e⟩ := h i
  have d : (hs i).natDegree = (r i).natDegree := by rw [← e, m.natDegree_map]
  have ir' := Monic.irreducible_of_irreducible_map ρ (hs i) m (e ▸ ir i)
  have sep := PerfectField.separable_of_irreducible (ir i)
  refine
    ⟨m, e, d, ir', AdjoinRoot.isDomain_of_prime ir'.prime,
      etale _ m (m.isCoprime_of_isCoprime_map ρ ?_), ?_⟩
  · rw [← derivative_map, e]; exact sep
  · exact (AdjoinRoot.powerBasis' m).finrank.trans d

private noncomputable def factors (c : k) : List k[X] :=
  if c = 1 then [lin 2, lin 3, lin 4] else if c = 2 then [lin 1, quad] else [cubic c]

private noncomputable abbrev block (c : k) (i : Fin (factors c).length) :=
  (factors c)[i.val]

private lemma residues (c : k) (nz : c ≠ 0) :
    cubic c = ∏ i, block c i ∧
      (∀ i,
          (block c i).Monic ∧
            Irreducible (block c i) ∧
              (block c i).natDegree ≤ 3 ∧
                ((block c i).natDegree = 1 ∨ (block c i).natDegree.Prime)) ∧
        Pairwise fun i j => IsCoprime (block c i) (block c j) := by
  classical
  have nm (x : k) : (cubic x).Monic := by unfold cubic; monicity!
  have qm : quad.Monic := by unfold quad; monicity!
  have dq : quad.natDegree = 2 := by unfold quad; compute_degree!
  have dc (x : k) : (cubic x).natDegree = 3 := by unfold cubic; compute_degree!
  have li (x : k) :
    (lin x).Monic ∧
      Irreducible (lin x) ∧
        (lin x).natDegree ≤ 3 ∧ ((lin x).natDegree = 1 ∨ (lin x).natDegree.Prime) :=
    ⟨monic_X_sub_C _, irreducible_X_sub_C _, by rw [natDegree_X_sub_C]; decide,
      Or.inl (natDegree_X_sub_C _)⟩
  have qi :
    quad.Monic ∧
      Irreducible quad ∧
        quad.natDegree ≤ 3 ∧ (quad.natDegree = 1 ∨ quad.natDegree.Prime) :=
    ⟨qm, cases5.2.2.1, by rw [dq]; decide, Or.inr (by rw [dq]; decide)⟩
  have ci (x : k) (ir : Irreducible (cubic x)) :
    (cubic x).Monic ∧
      Irreducible (cubic x) ∧
        (cubic x).natDegree ≤ 3 ∧ ((cubic x).natDegree = 1 ∨ (cubic x).natDegree.Prime) :=
    ⟨nm _, ir, by rw [dc], Or.inr (by rw [dc]; decide)⟩
  rcases cases5 with ⟨a, b, q, g, h⟩
  rcases (show ∀ c : k, c ≠ 0 → c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by decide +kernel) c nz with
    rfl | rfl | rfl | rfl
  · change cubic 1 = (∏ i : Fin 3, [lin 2, lin 3, lin 4][i.val]) ∧ _
    refine ⟨by simpa [Fin.prod_univ_succ, mul_assoc] using a, ?_, ?_⟩
    · change ∀ i : Fin 3, _; intro i; fin_cases i <;> exact li _
    · change
        Pairwise fun i j : Fin 3 =>
          IsCoprime ([lin 2, lin 3, lin 4][i.val]) ([lin 2, lin 3, lin 4][j.val])
      intro i j neq
      fin_cases i <;> fin_cases j <;>
        first
        | exact (neq rfl).elim
        | exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by decide))
  · change cubic 2 = (∏ i : Fin 2, [lin 1, quad][i.val]) ∧ _
    refine ⟨by simpa [Fin.prod_univ_succ] using b, ?_, ?_⟩
    · change ∀ i : Fin 2, _; intro i; fin_cases i
      · exact li 1
      · exact qi
    · have cp : IsCoprime (lin 1) quad :=
        (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
          (by
            rw [dvd_iff_isRoot]; change ¬quad.eval 1 = 0
            simp only [quad, eval_add, eval_pow, eval_mul, eval_X, eval_C]; decide)
      change
        Pairwise fun i j : Fin 2 =>
          IsCoprime ([lin 1, quad][i.val]) ([lin 1, quad][j.val])
      intro i j n
      fin_cases i <;> fin_cases j <;>
        first
        | exact (n rfl).elim
        | exact cp
        | exact cp.symm
  all_goals
    change _ = (∏ i : Fin 1, [_][i.val]) ∧ _; refine ⟨by simp, ?_, ?_⟩
    · change ∀ i : Fin 1, _; intro i; fin_cases i
      first
      | exact ci 3 g
      | exact ci 4 h
    · change Pairwise fun i j : Fin 1 => _; intro i j n
      exact (n (Subsingleton.elim ..)).elim

private lemma baseChange {R F : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field F] [Finite F] [Algebra k F] (ρ : R →+* F)
    (sur : Function.Surjective ρ) [IsLocalHom ρ] [IsAdicComplete (maximalIdeal R) R]
    (g : k[X]) (m : g.Monic) (ir : Irreducible g) (small : g.natDegree ≤ 3)
    (dp : g.natDegree = 1 ∨ g.natDegree.Prime) (f : R[X]) (mf : f.Monic)
    (rf : f.map ρ = g.map (algebraMap k F)) :
    let d := g.natDegree
    let n := Nat.gcd d (finrank k F)
    ∃ hs : Fin n → R[X],
      f = ∏ i, hs i ∧
        Nonempty (AdjoinRoot f ≃ₐ[R] (∀ i, AdjoinRoot (hs i))) ∧
          ∀ i,
            (hs i).Monic ∧
              Irreducible (hs i) ∧
                Irreducible ((hs i).map ρ) ∧
                  IsDomain (AdjoinRoot (hs i)) ∧
                    Algebra.Etale R (AdjoinRoot (hs i)) ∧
                      (hs i).natDegree = d / n ∧ finrank R (AdjoinRoot (hs i)) = d / n := by
  obtain ⟨r, eq, info, cop⟩ := changeDegree (F := F) g m ir small dp
  obtain ⟨hs, h, e, z⟩ :=
    package ρ sur f mf r (rf.trans eq) (fun i => (info i).1) (fun i => (info i).2.1) cop
  exact
    ⟨hs, h, e, fun i =>
      ⟨(z i).1, (z i).2.2.2.1, (z i).2.1 ▸ (info i).2.1, (z i).2.2.2.2.1,
        (z i).2.2.2.2.2.1, (z i).2.2.1.trans (info i).2.2,
        (z i).2.2.2.2.2.2.trans (info i).2.2⟩⟩

private lemma completeBasis {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (I : Ideal R) [IsAdicComplete I R] (b : Basis (Fin n) R S) :
    IsAdicComplete (I.map (algebraMap R S)) S := by
  classical
  apply (IsAdicComplete.map_algebraMap_iff I S).mpr
  apply (AdicCompletion.of_bijective_iff (I := I) (M := S)).mp
  let E := b.equivFun
  let F := (AdicCompletion.congr I E).trans (AdicCompletion.piEquivFin I n)
  have act (s : S) (i : Fin n) :
    F (AdicCompletion.of I S s) i = AdicCompletion.of I R (E s i) := by
    change AdicCompletion.piEquivOfFintype I _ (AdicCompletion.congr I E _) i = _
    simp only [AdicCompletion.piEquivOfFintype_apply, AdicCompletion.congr_apply,
      AdicCompletion.map_of, AdicCompletion.pi, LinearMap.pi_apply, LinearMap.proj_apply]
    rfl
  let T := Equiv.ofBijective (AdicCompletion.of I R) (AdicCompletion.of_bijective I R)
  let eq :=
    E.toEquiv.trans ((Equiv.piCongrRight (fun _ : Fin n => T)).trans F.symm.toEquiv)
  have h : (AdicCompletion.of I S : S → _) = eq := by
    funext x; apply F.injective
    change F _ = F (F.symm _); rw [F.apply_symm_apply]; funext i; exact act x i
  rw [h]; exact eq.bijective

private lemma localData (f : A[X]) (m : f.Monic) (ir : Irreducible (f.map red)) :
    ∃ _flatCubicLocalDomain : IsDomain (AdjoinRoot f),
      ∃ _flatCubicLocalRing : IsLocalRing (AdjoinRoot f),
        ∃ _flatCubicLocalHom : IsLocalHom (algebraMap A (AdjoinRoot f)),
          IsDiscreteValuationRing (AdjoinRoot f) ∧
            IsAdicComplete (maximalIdeal (AdjoinRoot f)) (AdjoinRoot f) ∧
              Algebra.Etale A (AdjoinRoot f) ∧
                Module.finrank (ResidueField A) (ResidueField (AdjoinRoot f)) =
                  f.natDegree := by
  have rf : Irreducible (f.map (residue A)) := by
    have h := ir
    change Irreducible (f.map PadicInt.toZMod) at h
    rw [PadicInt.toZMod_eq_residueField_comp_residue, ← map_map] at h
    exact
      (MulEquiv.irreducible_iff (f :=
            (mapEquiv (PadicInt.residueField (p := 5))).toMulEquiv)).mp
        h
  let _flatCubicDVRDomain :=
    AdjoinRoot.isDomain_of_prime (Monic.irreducible_of_irreducible_map red _ m ir).prime
  let _flatCubicLocalRing :=
    DVRResidue.adjoinRoot_isLocalRing_of_monic_of_irreducible_map m rf
  let _flatCubicLocalHom : IsLocalHom (algebraMap A (AdjoinRoot f)) :=
    DVRResidue.adjoinRoot_isLocalHom_of_irreducible_map rf
  let _flatCubicResidueFinite : Finite (ResidueField A) :=
    Finite.of_injective PadicInt.residueField PadicInt.residueField.injective
  have sep : f.Separable :=
    m.isCoprime_of_isCoprime_map (residue A)
      (by rw [← derivative_map]; exact PerfectField.separable_of_irreducible rf)
  let E := DVRResidue.residueFieldAlgEquivAdjoinRootOfMapEq _ rf rfl
  refine
    ⟨_flatCubicDVRDomain, _flatCubicLocalRing, _flatCubicLocalHom,
      DVRResidue.adjoinRoot_isDiscreteValuationRing_of_monic_of_irreducible_map m rf, ?_,
      etale _ m sep, ?_⟩
  · rw [DVRResidue.maximalIdeal_adjoinRoot_eq_map rf]
    exact completeBasis _ (AdjoinRoot.powerBasis' m).basis
  · exact
      E.toLinearEquiv.finrank_eq.trans
        ((AdjoinRoot.powerBasis' (m.map _)).finrank.trans (m.natDegree_map _))

private lemma same (f g : A[X]) (fm : f.Monic) (gm : g.Monic)
    (fi : Irreducible (f.map red)) (gi : Irreducible (g.map red))
    (eq : f.natDegree = g.natDegree) : Nonempty (AdjoinRoot f ≃ₐ[A] AdjoinRoot g) := by
  classical
  obtain
    ⟨_flatCubicLeftDomain, _flatCubicLeftLocal, _flatCubicLeftLocalHom, _flatCubicLeftDVR,
      _flatCubicLeftComplete, _flatCubicLeftEtale, lf⟩ :=
    localData f fm fi
  obtain
    ⟨_flatCubicRightDomain, _flatCubicRightLocal, _flatCubicRightLocalHom,
      _flatCubicRightDVR, _flatCubicRightComplete, _flatCubicRightEtale, rg⟩ :=
    localData g gm gi
  let _flatCubicLeftFinite := fm.finite_adjoinRoot
  let _flatCubicRightFinite := gm.finite_adjoinRoot
  let _flatCubicResidueFinite : Finite (ResidueField A) :=
    Finite.of_injective PadicInt.residueField PadicInt.residueField.injective
  let F := ResidueField A; let L := ResidueField (AdjoinRoot f)
  let M := ResidueField (AdjoinRoot g)
  have r : finrank F L = finrank F M := lf.trans (eq.trans rg.symm)
  have pos : 0 < f.natDegree := by
    rw [← fm.natDegree_map red]
    exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible fi)
  let _flatCubicLeftDim : FiniteDimensional F L :=
    Module.finite_of_finrank_pos (lf ▸ pos)
  let _flatCubicRightDim : FiniteDimensional F M :=
    Module.finite_of_finrank_pos (rg ▸ eq ▸ pos)
  let _flatCubicRightCard : Finite M := Module.finite_of_finite F (M := M)
  obtain ⟨a⟩ :=
    FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := L) (L := M) (r ▸ dvd_refl _)
  let E :=
    AlgEquiv.ofBijective a
      ⟨a.injective,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank r).mp
          (show Function.Injective a.toLinearMap from a.injective)⟩
  obtain ⟨e, _, _⟩ := DVRResidue.exists_algEquiv_lift_residueField_of_isAdicComplete E
  exact ⟨e⟩

private lemma linearDisc (f : A[X]) (m : f.Monic) (r : k) (eq : f.map red = lin r) :
    ∃ x : A, red x = r ∧ f = lin x ∧ Nonempty (AdjoinRoot f ≃ₐ[A] A) := by
  have d : f.natDegree = 1 := by rw [← m.natDegree_map red, eq, natDegree_X_sub_C]
  let a := -f.coeff 0
  have e : f = lin a := by
    simpa only [lin, a, map_neg, sub_neg_eq_add] using m.eq_X_add_C d
  have rx := congrArg (fun p : k[X] => p.coeff 0) eq
  refine
    ⟨a, ?_, e, ⟨(AdjoinRoot.algEquivOfEq A _ _ e).trans (quotientSpanXSubCAlgEquiv a)⟩⟩
  simpa [lin, a, map_neg, coeff_map, coeff_X_zero] using congrArg Neg.neg rx

/-- **Three splitting patterns above the same horizontal Newton polygon.**
Over the five-adic integers, consider all monic cubics $f$ with $f\equiv X^3+X^2+X+a\pmod 5$,
$a\in\{1,2,3,4\}$; all coefficients are units. For $a=1$ the quotient $\mathbb Z_5[X]/(f)$ is a
product of three copies of $\mathbb Z_5$, with roots reducing to $2,3,4$. For $a=2$ it is
$\mathbb Z_5$ times the unramified quadratic extension. For $a=3,4$ it is the unramified cubic
extension, the same up to isomorphism. After unramified base change of degree m, a degree d factor
breaks into gcd(d,m) factors, each of degree d/gcd(d,m). The factors are finite free étale domains
and the decompositions are isomorphisms of integral algebras, not merely residue-degree data.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Exercise 7-8(a), p. 134, solution p. 158. The exercise compares two cubics; the full
coefficient discs, quotient algebras and base changes are derived here. -/
public theorem five_adic_flat_cubic_splitting_discs :
    let _flatCubicFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ρ : ℤ_[5] →+* ZMod 5 := PadicInt.toZMod
    let p (c : ZMod 5) : Polynomial (ZMod 5) := X ^ 3 + X ^ 2 + X + C c
    let l (a : ZMod 5) : Polynomial (ZMod 5) := X - C a
    let factors (c : ZMod 5) : List (Polynomial (ZMod 5)) :=
      if c = 1 then [l 2, l 3, l 4]
      else if c = 2 then [l 1, X ^ 2 + C 2 * X + C 3] else [p c]
    (∀ c : ZMod 5,
        c ≠ 0 →
          ∀ f : Polynomial ℤ_[5],
            f.Monic →
              f.map ρ = p c →
                (∀ j : ℕ, j ≤ 3 → IsUnit (f.coeff j)) ∧
                  ∃ hs : Fin (factors c).length → Polynomial ℤ_[5],
                    f = ∏ i, hs i ∧
                      Nonempty (AdjoinRoot f ≃ₐ[ℤ_[5]] (∀ i, AdjoinRoot (hs i))) ∧
                        ∀ i,
                          let g := (factors c)[i.val]
                          let d := g.natDegree
                          (hs i).Monic ∧
                            (hs i).map ρ = g ∧
                              (hs i).natDegree = d ∧
                                Irreducible (hs i) ∧
                                  IsDomain (AdjoinRoot (hs i)) ∧
                                    Algebra.Etale ℤ_[5] (AdjoinRoot (hs i)) ∧
                                      finrank ℤ_[5] (AdjoinRoot (hs i)) = d ∧
                                        (∀ a : ZMod 5,
                                            g = l a →
                                              ∃ x : ℤ_[5],
                                                ρ x = a ∧
                                                  hs i = X - C x ∧
                                                    Nonempty
                                                      (AdjoinRoot (hs i) ≃ₐ[ℤ_[5]]
                                                        ℤ_[5])) ∧
                                          (∀ (R F : Type) [CommRing R] [IsDomain R]
                                            [IsDiscreteValuationRing R] [Field F]
                                            [Finite F] [Algebra (ZMod 5) F] (φ : R →+* F),
                                            Function.Surjective φ →
                                              ∀ [IsLocalHom φ]
                                                [IsAdicComplete (maximalIdeal R) R]
                                                (b : R[X]),
                                                b.Monic →
                                                  b.map φ =
                                                      g.map (algebraMap (ZMod 5) F) →
                                                    let n :=
                                                      Nat.gcd d (finrank (ZMod 5) F)
                                                    ∃ bs : Fin n → R[X],
                                                      b = ∏ j, bs j ∧
                                                        Nonempty
                                                            (AdjoinRoot b ≃ₐ[R]
                                                              (∀ j, AdjoinRoot (bs j))) ∧
                                                          ∀ j,
                                                            (bs j).Monic ∧
                                                              Irreducible (bs j) ∧
                                                                Irreducible
                                                                    ((bs j).map φ) ∧
                                                                  IsDomain
                                                                      (AdjoinRoot
                                                                        (bs j)) ∧
                                                                    Algebra.Etale R
                                                                        (AdjoinRoot
                                                                          (bs j)) ∧
                                                                      (bs j).natDegree =
                                                                          d / n ∧
                                                                        finrank R
                                                                            (AdjoinRoot
                                                                              (bs j)) =
                                                                          d / n)) ∧
      (∀ (c c' : ZMod 5) (f h : Polynomial ℤ_[5]),
        (c = 3 ∨ c = 4) →
          (c' = 3 ∨ c' = 4) →
            f.Monic →
              h.Monic →
                f.map ρ = p c →
                  h.map ρ = p c' → Nonempty (AdjoinRoot f ≃ₐ[ℤ_[5]] AdjoinRoot h)) := by
  intro _flatCubicFivePrime ρ p l fs; have sur := ZMod.ringHom_surjective red
  let _flatCubicLocalReduction : IsLocalHom red := IsLocalHom.of_surjective red sur
  constructor
  · intro c nz f mf eq; obtain ⟨prod, props, cop⟩ := residues c nz
    obtain ⟨hs, h, e, info⟩ :=
      package red sur f mf (block c) (eq.trans prod) (fun i => (props i).1)
        (fun i => (props i).2.1) cop
    refine ⟨?_, hs, h, e, ?_⟩
    · intro j le; apply IsUnit.of_map red; rw [← coeff_map, eq]
      change IsUnit ((cubic c).coeff j)
      interval_cases j <;> simp [cubic, coeff_X_pow, coeff_X, coeff_C, nz]
    · intro i g d; obtain ⟨m, rf, de, ir, dom, et, rank⟩ := info i
      obtain ⟨mon, irr, sm, pr⟩ := props i
      exact
        ⟨m, rf, de, ir, dom, et, rank, fun a eq => linearDisc _ m a (rf.trans eq),
          fun R F _ _ _ _ _ _ φ sur _ _ b bm h => baseChange φ sur g mon irr sm pr b bm h⟩
  · intro c c' f h hc hc' fm hm rf rh
    have ir {c : k} (hc : c = 3 ∨ c = 4) : Irreducible (cubic c) :=
      hc.elim (fun e => e ▸ cases5.2.2.2.1) (fun e => e ▸ cases5.2.2.2.2)
    apply same _ _ fm hm (rf ▸ ir hc) (rh ▸ ir hc')
    rw [← fm.natDegree_map red, ← hm.natDegree_map red, rf, rh]
    have dc (k : ZMod 5) : (p k).natDegree = 3 := by dsimp [p]; compute_degree!
    rw [dc, dc]


end Polynomial
