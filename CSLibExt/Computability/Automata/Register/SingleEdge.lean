/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.OneRegisterWQO

/-!
# A quantifier-free register automaton cannot recognize the source of a single edge

Take the directed graph on the natural numbers with sole edge `0 → 1`. Its automorphisms fix
both endpoints and freely permute the other atoms. The language consisting of the one-letter
word `0` is equivariant and has only finitely many residuals. Nonetheless no register automaton
with initially empty registers can recognize it: on the first letter the only available
arguments of a relation test are the letter itself, and the edge relation is irreflexive.

This distinguishes orbit-finite deterministic automata from syntactic register automata over a
nonhomogeneous signature. In particular, when interpreting the Myhill–Nerode characterization
in §5 of Klin, Lasota and Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), oligomorphicity alone does not suffice for
the converse with quantifier-free register guards. The example does not contradict either
collapse theorem: the language is not even nondeterministically register-recognizable.
-/

@[expose] public section

namespace Cslib.Automata.Register.SingleEdge

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-- One binary edge symbol, without any constant or unary symbols naming its endpoints. -/
inductive EdgeSig : ℕ → Type
  | edge : EdgeSig 2

/-- The countably infinite structure with one directed edge, from `0` to `1`. -/
def atoms : RelStructure EdgeSig ℕ where
  interp | .edge, v => v 0 = 0 ∧ v 1 = 1

/-- The unit-labeled data language whose only member is the one-letter word at the source. -/
def sourceLanguage : Language (Unit × ℕ) := {[((), 0)]}

private theorem fixesEnds (g : RelAut atoms) : g.toEquiv 0 = 0 ∧ g.toEquiv 1 = 1 := by
  let v : Fin 2 → ℕ := fun i => if i = 0 then 0 else 1
  have hv : atoms.interp EdgeSig.edge v := ⟨rfl, rfl⟩
  exact (g.map_rel_iff EdgeSig.edge v).mpr hv

private def liftFixing (p : Equiv.Perm ℕ) (h0 : p 0 = 0) (h1 : p 1 = 1) : RelAut atoms where
  toEquiv := p
  map_rel_iff' := by
    rintro _ ⟨⟩ v
    change (p (v 0) = 0 ∧ p (v 1) = 1) ↔ v 0 = 0 ∧ v 1 = 1
    exact ⟨fun h => ⟨p.injective (h.1.trans h0.symm), p.injective (h.2.trans h1.symm)⟩,
      fun h => ⟨(congrArg p h.1).trans h0, (congrArg p h.2).trans h1⟩⟩

private def pad {n : ℕ} (v : Fin n → ℕ) : Fin (n + 2) → ℕ := Fin.cons 0 (Fin.cons 1 v)

/-- Prepending the endpoints injects the orbits of `n`-tuples into the equality orbits of
`(n + 2)`-tuples. In particular the single-edge structure is oligomorphic. -/
theorem oligomorphic : Oligomorphic atoms := by
  intro n
  let E := RelAut (eqStructure ℕ)
  let _ : Finite (MulAction.orbitRel.Quotient E (Fin (n + 2) → ℕ)) :=
    oligomorphic_eqStructure ℕ (n + 2)
  let f := Quotient.map (sa := MulAction.orbitRel (RelAut atoms) (Fin n → ℕ))
    (sb := MulAction.orbitRel E (Fin (n + 2) → ℕ)) pad (by
      rintro u v ⟨g, hg⟩
      refine ⟨(RelAut.eqAutEquivPerm ℕ).symm g.toEquiv, funext ?_⟩
      intro k
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) k
      · exact (fixesEnds g).1
      · exact (fixesEnds g).2
      · exact congrFun hg i)
  refine Finite.of_injective f ?_
  intro q q'
  refine Quotient.inductionOn₂ q q' ?_
  intro u v h
  obtain ⟨p, hp⟩ := Quotient.exact (show (⟦pad u⟧ :
    MulAction.orbitRel.Quotient E (Fin (n + 2) → ℕ)) = ⟦pad v⟧ from h)
  have h0 : p.toEquiv 0 = 0 := congrFun hp 0
  have h1 : p.toEquiv 1 = 1 := congrFun hp (Fin.succ (0 : Fin (n + 1)))
  exact Quotient.sound ⟨liftFixing p.toEquiv h0 h1,
    funext (fun i => (show p.toEquiv (v i) = u i from congrFun hp i.succ.succ))⟩

private def mark (a : ℕ) : Fin 3 := if a = 0 then 0 else if a = 1 then 1 else 2

private def expanded {X : Type} (B : LabeledSubstructure ℕ X) :
    LabeledSubstructure ℕ (Fin 3 × Option X) where
  carrier := insert 0 (insert 1 B.carrier)
  label a := (mark a.1, if h : a.1 ∈ B.carrier then some (B.label ⟨a.1, h⟩) else none)

/-- Finite labeled substructures are well-quasi-ordered by restrictions of automorphisms.
Include both endpoints in every domain with distinct labels, recording absence by `none`;
then use the labeled WQO of pure equality atoms. -/
theorem admitsWQO : AdmitsWQO atoms := by
  classical
  intro X _ seq
  obtain ⟨i, j, hij, p, hm, hl⟩ :=
    admitsWQO_eqStructure ℕ (Fin 3 × Option X) (fun n => expanded (seq n))
  have hm0 : mark (p.toEquiv 0) = 0 :=
    (congrArg Prod.fst (hl 0 (by simp [expanded]))).symm
  have hm1 : mark (p.toEquiv 1) = 1 :=
    (congrArg Prod.fst (hl 1 (by simp [expanded]))).symm
  have h0 : p.toEquiv 0 = 0 := by
    by_contra h
    by_cases h' : p.toEquiv 0 = 1 <;> simp [mark, h, h'] at hm0
  have h1 : p.toEquiv 1 = 1 := by
    by_contra h
    by_cases h' : p.toEquiv 1 = 0 <;> simp [mark, h, h'] at hm1
  have hlabel (b : ℕ) (hb : b ∈ (seq i).carrier) :
      ∃ h : p.toEquiv b ∈ (seq j).carrier, (seq i).label ⟨b, hb⟩ = (seq j).label ⟨_, h⟩ := by
    have he := congrArg Prod.snd (hl b (by simp [expanded, hb]))
    change (if h : b ∈ (seq i).carrier then some ((seq i).label ⟨b, h⟩) else none) =
      (if h : p.toEquiv b ∈ (seq j).carrier then some ((seq j).label ⟨_, h⟩) else none) at he
    by_cases h : p.toEquiv b ∈ (seq j).carrier
    · exact ⟨h, by simpa [hb, h] using he⟩
    · simp [hb, h] at he
  exact ⟨i, j, hij, liftFixing p.toEquiv h0 h1,
    fun b hb => (hlabel b hb).choose, fun b hb => (hlabel b hb).choose_spec⟩

/-- Every automorphism fixes the unique accepted word. -/
theorem sourceLanguage_equivariant : IsEquivariantLang (RelAut atoms) sourceLanguage := by
  intro g
  have hs : actWord g [((), 0)] = [((), 0)] := by
    change [((), g.toEquiv 0)] = [((), 0)]
    rw [(fixesEnds g).1]
  ext w
  change (∃ v, v = [((), 0)] ∧ actWord g v = w) ↔ w = [((), 0)]
  exact ⟨fun ⟨_, rfl, h⟩ => h.symm.trans hs, fun h => ⟨_, rfl, hs.trans h.symm⟩⟩

private theorem dead {u : List (Unit × ℕ)} (hu : u ≠ []) (hn : u ≠ [((), 0)])
    (z : List (Unit × ℕ)) : u ++ z ≠ [((), 0)] := by
  cases z with
  | nil => simpa using hn
  | cons a z =>
    intro h
    have hh := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hh
    have hpos : 0 < u.length := List.length_pos_iff.mpr hu
    omega

/-- All residuals are represented by `[]`, `[0]`, or `[1]`. Thus the Nerode quotient is
finite even before taking the quotient by atom permutations. -/
theorem finite_nerodeClass :
    Finite (DataNerodeClass sourceLanguage sourceLanguage_equivariant) := by
  classical
  let cl := DataNerodeClass.mkClass (hL := sourceLanguage_equivariant)
  let R : Finset (DataNerodeClass sourceLanguage sourceLanguage_equivariant) :=
    {cl [], cl [((), 0)], cl [((), 1)]}
  have hf : (Set.univ : Set
      (DataNerodeClass sourceLanguage sourceLanguage_equivariant)).Finite := by
    refine R.finite_toSet.subset ?_
    rintro ⟨q⟩ _
    induction q using Quotient.inductionOn with
    | _ u =>
      change cl u ∈ R
      by_cases h : u = []
      · simp [R, h]
      by_cases h' : u = [((), 0)]
      · simp [R, h']
      have hdead : cl u = cl [((), 1)] := by
        apply DataNerodeClass.mkClass_eq_iff.mpr
        rw [nerodeRel_iff]
        intro z
        exact iff_of_false (dead h h' z) (dead (by decide) (by decide) z)
      simp [R, hdead]
  exact Set.finite_univ_iff.mp hf

private theorem constVar {r : ℕ} (x : ℕ) (v : Option (Fin r)) :
    QFFormula.evalVar (fun _ => x) x v = x := by cases v <;> rfl

private theorem uniformGuard {r : ℕ} (x y : ℕ) (φ : QFFormula EdgeSig r) :
    QFFormula.evalTotal atoms (fun _ => x) x φ ↔ QFFormula.evalTotal atoms (fun _ => y) y φ := by
  induction φ with
  | top | bot => rfl
  | eq a b => simp only [QFFormula.evalTotal, constVar]
  | rel R vs => cases R; simp only [QFFormula.evalTotal, atoms, constVar]; omega
  | neg _ ih => exact not_congr ih
  | and _ _ i j => exact and_congr i j
  | or _ _ i j => exact or_congr i j

/-- From empty registers a guard has the same truth value on every input atom. -/
theorem same_empty_guard {r : ℕ} (x y : ℕ) (φ : QFFormula EdgeSig r) :
    QFFormula.evalPartial atoms (fun _ => none) x φ ↔
      QFFormula.evalPartial atoms (fun _ => none) y φ :=
  and_congr_right fun _ => uniformGuard x y φ

/-- If a register automaton accepts one one-letter word it accepts all one-letter words with
that label. This is a property of the syntactic guards, not of the automorphism group. -/
theorem mem_singleton_iff {S Q : Type*} {r : ℕ} (A : RegisterAutomaton atoms S Q r)
    (s : S) (x y : ℕ) : [(s, x)] ∈ A.language ↔ [(s, y)] ∈ A.language := by
  suffices h : ∀ a b : ℕ, [(s, a)] ∈ A.language → [(s, b)] ∈ A.language from ⟨h x y, h y x⟩
  rintro a b ⟨c, ⟨q, hq, run⟩, ha⟩
  cases run with
  | cons hs hn =>
    cases hn
    obtain ⟨t, ht, hsrc, hlab, hdst, hg, _⟩ := hs
    let d : Config Q ℕ r := ⟨c.state, Config.update (Config.init q).regs t.store b⟩
    have hy : A.Step (Config.init q) (s, b) d :=
      ⟨t, ht, hsrc, hlab, hdst, (same_empty_guard a b t.guard).mp hg, rfl⟩
    exact ⟨d, ⟨q, hq, .cons hy (.nil _)⟩, ha⟩

/-- No register automaton over this signature recognizes the source-word language. -/
theorem not_nraRecognizable : ¬IsNRARecognizable atoms sourceLanguage := by
  rintro ⟨r, _, Q, _, A, heq⟩
  have h0 : [((), 0)] ∈ A.language := by rw [heq]; rfl
  have h1 := (mem_singleton_iff A () 0 1).mp h0
  rw [heq] at h1
  change [((), (1 : ℕ))] = [((), 0)] at h1
  cases h1

/-- An oligomorphic atom structure and an equivariant language with a finite Nerode quotient
do not in general give a deterministic register automaton with quantifier-free guards. -/
theorem orbitFinite_nerodeClass_not_draRecognizable :
    OrbitFinite (RelAut atoms) ℕ (Set.univ : Set
      (DataNerodeClass sourceLanguage sourceLanguage_equivariant)) ∧
      ¬IsDRARecognizable atoms sourceLanguage := by
  let _ := finite_nerodeClass
  exact ⟨orbitFinite_of_finite (S := (∅ : Finset ℕ)) (fun _ _ => Set.smul_set_univ)
    (Set.finite_univ), fun h => not_nraRecognizable h.toNRA⟩

end Cslib.Automata.Register.SingleEdge
