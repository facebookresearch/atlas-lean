/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy

/-!
# Strictness of the arithmetical hierarchy

For every `n`, there is a set of naturals in `Σₙ₊₁` that is not in `Σₙ`
(`Cslib.HierarchyStrictnessWanted.hierarchy_strict`). The proof builds a
universal predicate for `Σₙ₊₁` at each level and diagonalises against it.

Source: Soare, *Recursively Enumerable Sets and Degrees*, Ch. I,
Theorem 4.6; Rogers, *Theory of Recursive Functions and Effective
Computability*, §13.5.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.HierarchyStrictnessWanted

open Cslib.Decidability

private def univ : ℕ → (ℕ → Prop)
  | 0 => fun w ↦ ((Denumerable.ofNat Nat.Partrec.Code w.unpair.1).eval w.unpair.2).Dom
  | n + 1 => fun w ↦ ∃ y, ¬ univ n (Nat.pair w.unpair.1 (Nat.pair w.unpair.2 y))

private theorem univ_zero (w : ℕ) :
    univ 0 w = ((Denumerable.ofNat Nat.Partrec.Code w.unpair.1).eval w.unpair.2).Dom := rfl

private theorem univ_succ (n w : ℕ) :
    univ (n + 1) w = ∃ y, ¬ univ n (Nat.pair w.unpair.1 (Nat.pair w.unpair.2 y)) := rfl

private theorem compl_aux : ∀ n : ℕ,
    (∀ P : ℕ → Prop, IsSigma n P → IsPi n (fun x ↦ ¬ P x)) ∧
    (∀ P : ℕ → Prop, IsPi n P → IsSigma n (fun x ↦ ¬ P x)) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun _ hP ↦ ComputablePred.not hP, fun _ hP ↦ ComputablePred.not hP⟩
  | succ n ih =>
    obtain ⟨ihS, ihP⟩ := ih
    refine ⟨?_, ?_⟩
    · intro P hP
      obtain ⟨Q, hQ, hiff⟩ := hP
      exact ⟨fun z ↦ ¬ Q z, ihP Q hQ, fun x ↦ (not_congr (hiff x)).trans not_exists⟩
    · intro P hP
      obtain ⟨Q, hQ, hiff⟩ := hP
      exact ⟨fun z ↦ ¬ Q z, ihS Q hQ, fun x ↦ (not_congr (hiff x)).trans not_forall⟩

private theorem computable_pair_diag : Computable (fun x : ℕ ↦ Nat.pair x x) :=
  computable_pair.comp Computable.id Computable.id

private theorem computable_reshuffle : Computable (fun z : ℕ ↦
    Nat.pair z.unpair.1.unpair.1 (Nat.pair z.unpair.1.unpair.2 z.unpair.2)) :=
  computable_pair.comp (computable_unpair_fst.comp computable_unpair_fst)
    (computable_pair.comp (computable_unpair_snd.comp computable_unpair_fst)
      computable_unpair_snd)

private theorem univ_mem (n : ℕ) : IsSigma (n + 1) (univ n) := by
  induction n with
  | zero =>
    exact sigma_one_eq_re.2 (Partrec.dom_re (Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat Nat.Partrec.Code).comp computable_unpair_fst)
      computable_unpair_snd))
  | succ n ih =>
    have hQ : IsPi (n + 1) (fun z ↦ ¬ univ n (Nat.pair z.unpair.1.unpair.1
        (Nat.pair z.unpair.1.unpair.2 z.unpair.2))) :=
      (comp_closure (n + 1)).2 _ ((compl_aux (n + 1)).1 _ ih) _ computable_reshuffle
    refine ⟨fun z ↦ ¬ univ n (Nat.pair z.unpair.1.unpair.1
      (Nat.pair z.unpair.1.unpair.2 z.unpair.2)), hQ, fun x ↦ ?_⟩
    simp only [univ_succ, Nat.unpair_pair]

private theorem univ_universal (n : ℕ) : ∀ P : ℕ → Prop, IsSigma (n + 1) P →
    ∃ e : ℕ, ∀ x : ℕ, P x ↔ univ n (Nat.pair e x) := by
  induction n with
  | zero =>
    intro P hP
    have hRE : REPred P := sigma_one_eq_re.1 hP
    have hP' : Partrec (fun a : ℕ ↦ Part.assert (P a) (fun _ ↦ Part.some ())) := hRE
    have hf : Partrec (fun a : ℕ ↦
        (Part.assert (P a) (fun _ ↦ Part.some ())).map (fun _ ↦ (0 : ℕ))) :=
      hP'.map (Computable.const (0 : ℕ)).to₂
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf)
    refine ⟨Encodable.encode c, fun x ↦ ?_⟩
    have hiff : ∀ x, P x ↔ (Nat.Partrec.Code.eval c x).Dom := fun x ↦ by
      rw [hc]
      change P x ↔ ((Part.assert (P x) (fun _ ↦ Part.some ())).map (fun _ ↦ (0 : ℕ))).Dom
      rw [Part.map_Dom]
      constructor
      · intro h
        exact Part.dom_iff_mem.2 ⟨(), Part.mem_assert h (Part.mem_some_iff.2 rfl)⟩
      · intro hDom
        obtain ⟨z, hz⟩ := Part.dom_iff_mem.1 hDom
        obtain ⟨h, -⟩ := Part.mem_assert_iff.1 hz
        exact h
    have huniv : univ 0 (Nat.pair (Encodable.encode c) x) =
        (Nat.Partrec.Code.eval c x).Dom := by
      simp [univ_zero, Nat.unpair_pair, Denumerable.ofNat_encode]
    rw [huniv]
    exact hiff x
  | succ n ih =>
    intro P hP
    obtain ⟨Q, hQ, hiff⟩ := hP
    have hQneg : IsSigma (n + 1) (fun z ↦ ¬ Q z) := (compl_aux (n + 1)).2 Q hQ
    obtain ⟨e, he⟩ := ih (fun z ↦ ¬ Q z) hQneg
    refine ⟨e, fun x ↦ ?_⟩
    have hQiff : ∀ z, Q z ↔ ¬ univ n (Nat.pair e z) := fun z ↦
      not_not.symm.trans (not_congr (he z))
    calc P x ↔ ∃ y, Q (Nat.pair x y) := hiff x
      _ ↔ ∃ y, ¬ univ n (Nat.pair e (Nat.pair x y)) :=
        exists_congr fun y ↦ hQiff (Nat.pair x y)
      _ ↔ univ (n + 1) (Nat.pair e x) := by
        simp only [univ_succ, Nat.unpair_pair]

private theorem diag_not_mem (n : ℕ) :
    ¬ IsSigma (n + 1) (fun x ↦ ¬ univ n (Nat.pair x x)) := by
  intro h
  obtain ⟨e, he⟩ := univ_universal n _ h
  have hdiag : ¬ univ n (Nat.pair e e) ↔ univ n (Nat.pair e e) := he e
  have hne : ¬ univ n (Nat.pair e e) := fun hs ↦ (hdiag.mpr hs) hs
  exact hne (hdiag.mp hne)

private theorem diag_mem_pi (n : ℕ) :
    IsPi (n + 1) (fun x ↦ ¬ univ n (Nat.pair x x)) :=
  (comp_closure (n + 1)).2 _ ((compl_aux (n + 1)).1 _ (univ_mem n)) _ computable_pair_diag

/-- **The arithmetical hierarchy is strict**: at every level there is a
`Σₙ₊₁` set that is not `Σₙ` (diagonalisation against the `Σₙ` sets).
Source: Soare, *Recursively Enumerable Sets and Degrees*, Ch. I,
Theorem 4.6; Rogers, *Theory of Recursive Functions and Effective
Computability*, §13.5. -/
public theorem hierarchy_strict :
  ∀ n : ℕ, ∃ P : ℕ → Prop,
    Cslib.Decidability.IsSigma (n + 1) P ∧ ¬ Cslib.Decidability.IsSigma n P := by
  intro n
  cases n with
  | zero =>
    refine ⟨univ 0, univ_mem 0, ?_⟩
    intro h
    have hD : IsSigma 1 (fun x ↦ ¬ univ 0 (Nat.pair x x)) :=
      sigma_mono (n := 0) (computablePred_comp (ComputablePred.not h) computable_pair_diag)
    exact diag_not_mem 0 hD
  | succ n =>
    exact ⟨fun x ↦ ¬ univ n (Nat.pair x x), pi_subset_sigma_succ (diag_mem_pi n),
      diag_not_mem n⟩

end Cslib.HierarchyStrictnessWanted
