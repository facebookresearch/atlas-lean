/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormSubgame
public import MathlibExt.GameTheory.BackwardInduction

/-!
# Perfect-information trees as extensive-form games

A pure profile of an `ExtensiveFormGame` induces a law on payoff vectors. At a decision node
it follows the planned action, at a chance node it mixes the continuation laws, and when that
law is a point mass its value is the expected payoff. Renaming information sets along a map
preserves this law for the pulled-back plans.

A finite perfect-information tree `PerfectInfoGame` becomes an extensive-form game whose
information sets are the tree's own positions, one per decision node, with the node's actions.
A tree profile becomes a complete plan by reading its action at each position. Every tree
profile, and every complete plan read back as a tree profile, yields as a point mass the
payoff vector of the same terminal node, so payoffs in the two strategic forms agree.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994,
  Definition 89.1 (extensive games with perfect information) and Definition 200.1
  (extensive games with imperfect information), §11.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

universe u v v' w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

/-- Rename information sets along `f`, keeping the action type of each renamed set. -/
def relabel {I' : ι → Type v'} {A' : ∀ i, I' i → Type w} (f : ∀ i, I i → I' i) :
    ExtensiveFormGame ι I (fun i h => A' i (f i h)) → ExtensiveFormGame ι I' A'
  | .terminal v => .terminal v
  | .chance law next => .chance law fun a => relabel f (next a)
  | .decision i h next => .decision i (f i h) fun a => relabel f (next a)

/-- Renaming information sets preserves the payoff law of the pulled-back plans. -/
theorem payoffLaw_relabel {I' : ι → Type v'} {A' : ∀ i, I' i → Type w} (f : ∀ i, I i → I' i)
    (t : ExtensiveFormGame ι I (fun i h => A' i (f i h))) (σ : ∀ i, PureStrategy A' i) :
    (t.relabel f).payoffLaw σ = t.payoffLaw fun i h => σ i (f i h) := by
  induction t with
  | terminal v => exact (payoffLaw_terminal v σ).trans (payoffLaw_terminal v _).symm
  | chance law next ih =>
    change (chance law fun a => relabel f (next a)).payoffLaw σ = _
    rw [payoffLaw_chance, payoffLaw_chance]
    simp only [ih]
  | decision i h next ih =>
    change (decision i (f i h) fun a => relabel f (next a)).payoffLaw σ = _
    rw [payoffLaw_decision, payoffLaw_decision]
    exact ih _

/-- Read an occurrence of a relabelled tree as an occurrence of the original tree. -/
def unrelabelOcc {I' : ι → Type v'} {A' : ∀ i, I' i → Type w} (f : ∀ i, I i → I' i) :
    (t : ExtensiveFormGame ι I (fun i h => A' i (f i h))) → (t.relabel f).Occurrence →
      t.Occurrence
  | .terminal _, o => o
  | .chance _ _, none => none
  | .chance _ next, some o => some ⟨o.1, unrelabelOcc f (next o.1) o.2⟩
  | .decision _ _ _, none => none
  | .decision _ _ next, some o => some ⟨o.1, unrelabelOcc f (next o.1) o.2⟩

/-- Reading occurrences of a relabelled tree back as occurrences of the original is
injective. -/
theorem unrelabelOcc_injective {I' : ι → Type v'} {A' : ∀ i, I' i → Type w}
    (f : ∀ i, I i → I' i) (t : ExtensiveFormGame ι I (fun i h => A' i (f i h))) :
    Function.Injective (unrelabelOcc f t) := by
  induction t with
  | terminal _ => intro o o' h; exact h
  | chance law next ih =>
    rintro (_ | ⟨a, o⟩) (_ | ⟨b, o'⟩) h
    · rfl
    · cases h
    · cases h
    · obtain ⟨hab, ho⟩ := Sigma.mk.inj (Option.some.inj h)
      subst hab
      have ho' : o = o' := ih a (eq_of_heq ho)
      subst ho'
      rfl
  | decision i h next ih =>
    rintro (_ | ⟨a, o⟩) (_ | ⟨b, o'⟩) h
    · rfl
    · cases h
    · cases h
    · obtain ⟨hab, ho⟩ := Sigma.mk.inj (Option.some.inj h)
      subst hab
      have ho' : o = o' := ih a (eq_of_heq ho)
      subst ho'
      rfl

/-- **Root-label reconstruction under relabelling.** The label at an occurrence of a
relabelled tree is the renamed label at the corresponding occurrence of the original tree. -/
theorem rootLabel_subtreeAt_relabel {I' : ι → Type v'} {A' : ∀ i, I' i → Type w}
    (f : ∀ i, I i → I' i) : (t : ExtensiveFormGame ι I (fun i h => A' i (f i h))) →
    (o : (t.relabel f).Occurrence) →
    ((t.relabel f).subtreeAt o).rootLabel =
      (t.subtreeAt (unrelabelOcc f t o)).rootLabel.map fun x => ⟨x.1, f x.1 x.2⟩
  | .terminal _, _ => rfl
  | .chance _ _, none => rfl
  | .chance _ next, some o => rootLabel_subtreeAt_relabel f (next o.1) o.2
  | .decision _ _ _, none => rfl
  | .decision _ _ next, some o => rootLabel_subtreeAt_relabel f (next o.1) o.2

/-- Renaming information sets injectively preserves perfect information. -/
theorem IsPerfectInformation.relabel {I' : ι → Type v'} {A' : ∀ i, I' i → Type w}
    {f : ∀ i, I i → I' i} (hf : ∀ i, Function.Injective (f i))
    {t : ExtensiveFormGame ι I (fun i h => A' i (f i h))} (ht : t.IsPerfectInformation) :
    (t.relabel f).IsPerfectInformation := by
  rintro o o' ⟨x, hx, hx'⟩
  rw [rootLabel_subtreeAt_relabel] at hx hx'
  obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨y', hy', hyx'⟩ := Option.map_eq_some_iff.1 hx'
  have hyy : y' = y := by
    obtain ⟨hi, hh⟩ := Sigma.mk.inj (hyx'.trans hyx.symm)
    rcases y with ⟨i, h⟩
    rcases y' with ⟨i', h'⟩
    dsimp only at hi hh
    subst hi
    rw [hf i' (eq_of_heq hh)]
  subst hyy
  exact unrelabelOcc_injective f t (ht _ _ ⟨y', hy, hy'⟩)

end ExtensiveFormGame

namespace PerfectInfoGame

universe u

variable {ι : Type u}

/-- A position of a perfect-information tree: the root, or a first action followed by a
position of the chosen subtree. -/
def Position : PerfectInfoGame ι → Type
  | .leaf _ => PUnit
  | .node _ child => Option (Σ k, Position (child k))

/-- The largest action index at a position, `0` at a leaf. -/
def arityAt : (t : PerfectInfoGame ι) → t.Position → ℕ
  | .leaf _, _ => 0
  | .node _ (n := n) _, none => n
  | .node _ child, some p => arityAt (child p.1) p.2

/-- Information sets of the extensive form: every player's labels are the tree positions. -/
abbrev Info (t : PerfectInfoGame ι) : ι → Type := fun _ => t.Position

/-- Actions at a position are the node's action indices. -/
abbrev Act (t : PerfectInfoGame ι) : ∀ i, t.Info i → Type := fun _ p => Fin (t.arityAt p + 1)

/-- The extensive form of a perfect-information tree, with each decision node labelled by its
own position. -/
def toExtensiveForm : (t : PerfectInfoGame ι) → ExtensiveFormGame ι t.Info t.Act
  | .leaf v => .terminal v
  | .node j child =>
    .decision j (none : Position (.node j child)) fun a =>
      ExtensiveFormGame.relabel (A' := (PerfectInfoGame.node j child).Act)
        (fun _ p => (some ⟨a, p⟩ : Position (.node j child))) (toExtensiveForm (child a))

/-- The action a tree profile takes at a position (`0` at a leaf). -/
def Profile.actionAt : {t : PerfectInfoGame ι} → Profile t → (p : t.Position) →
    Fin (t.arityAt p + 1)
  | _, .leaf _, _ => 0
  | _, .node _ _ a _, none => a
  | _, .node _ _ _ sub, some p => (sub p.1).actionAt p.2

/-- The complete plan of a tree profile: every player reads the profile's action at every
position. -/
def Profile.toPlan {t : PerfectInfoGame ι} (τ : Profile t) :
    ∀ i, ExtensiveFormGame.PureStrategy t.Act i :=
  fun _ p => τ.actionAt p

/-- The tree profile in which each node's owner follows a complete plan. -/
def Profile.ofPlan : (t : PerfectInfoGame ι) → (∀ i, ExtensiveFormGame.PureStrategy t.Act i) →
    Profile t
  | .leaf v, _ => .leaf v
  | .node j child, σ =>
    .node j child (σ j none) fun k => ofPlan (child k) fun i p => σ i (some ⟨k, p⟩)

/-- Reading a tree profile as a plan and back recovers it. -/
theorem Profile.ofPlan_toPlan {t : PerfectInfoGame ι} (τ : Profile t) :
    Profile.ofPlan t τ.toPlan = τ := by
  induction τ with
  | leaf v => rfl
  | node j child a sub ih =>
    change Profile.node j child a (fun k => ofPlan (child k) (sub k).toPlan) = _
    simp only [ih]

/-- **Point-mass payoff law for complete plans.** For every complete plan of the embedded
extensive game, play gives the point mass at the terminal payoff vector of the tree profile
`Profile.ofPlan t σ`, in which the owner of each decision node follows the plan. -/
theorem payoffLaw_toExtensiveForm (t : PerfectInfoGame ι)
    (σ : ∀ i, ExtensiveFormGame.PureStrategy t.Act i) :
    t.toExtensiveForm.payoffLaw σ = PMF.pure (Profile.ofPlan t σ).outcome := by
  induction t with
  | leaf v => exact ExtensiveFormGame.payoffLaw_terminal v σ
  | node j child ih =>
    refine (ExtensiveFormGame.payoffLaw_decision (ι := ι) (I := (node j child).Info)
      (A := (node j child).Act) j (none : Position (node j child)) _ σ).trans ?_
    refine (ExtensiveFormGame.payoffLaw_relabel _ _ σ).trans ?_
    exact ih _ _

/-- **Point-mass payoff law for tree profiles.** For every tree profile, playing its complete
plan in the embedded extensive game gives the point mass at that profile's terminal payoff
vector. -/
theorem payoffLaw_toExtensiveForm_toPlan {t : PerfectInfoGame ι} (τ : Profile t) :
    t.toExtensiveForm.payoffLaw τ.toPlan = PMF.pure τ.outcome := by
  rw [payoffLaw_toExtensiveForm, Profile.ofPlan_toPlan]

/-- The extensive-form strategic payoff of a complete plan is the tree outcome of the profile
it induces. -/
theorem toStrategicGame_payoff_toExtensiveForm (t : PerfectInfoGame ι)
    (σ : ∀ i, ExtensiveFormGame.PureStrategy t.Act i) (i : ι) :
    t.toExtensiveForm.toStrategicGame.payoff i σ = (Profile.ofPlan t σ).outcome i :=
  ExtensiveFormGame.toStrategicGame_payoff_of_payoffLaw (payoffLaw_toExtensiveForm t σ) i

/-- **Root-label reconstruction for the embedding.** Below the first action `a`, every label
is a position of the chosen subtree prefixed by `a`. -/
theorem rootLabel_toExtensiveForm_some (j : ι) {n : ℕ} (child : Fin (n + 1) → PerfectInfoGame ι)
    (a : Fin (n + 1))
    (o : ((child a).toExtensiveForm.relabel (A' := (PerfectInfoGame.node j child).Act)
      fun _ p => (some ⟨a, p⟩ : Position (.node j child))).Occurrence) :
    ((PerfectInfoGame.node j child).toExtensiveForm.subtreeAt (some ⟨a, o⟩)).rootLabel =
      ((child a).toExtensiveForm.subtreeAt
        (ExtensiveFormGame.unrelabelOcc (A' := (PerfectInfoGame.node j child).Act)
          (fun _ p => (some ⟨a, p⟩ : Position (.node j child))) _ o)).rootLabel.map
          fun x => ⟨x.1, (some ⟨a, x.2⟩ : Position (.node j child))⟩ :=
  ExtensiveFormGame.rootLabel_subtreeAt_relabel _ _ o

/-- **The embedding has perfect information**: distinct occurrences of the extensive form never
share an information cell, since each cell is labelled by a single tree position. -/
theorem isPerfectInformation_toExtensiveForm (t : PerfectInfoGame ι) :
    t.toExtensiveForm.IsPerfectInformation := by
  induction t with
  | leaf v =>
    rintro o o' ⟨x, hx, -⟩
    cases hx
  | node j child ih =>
    have hrel (a) := (ih a).relabel (A' := (PerfectInfoGame.node j child).Act)
      (f := fun _ p => (some ⟨a, p⟩ : Position (.node j child)))
      fun _ p q h => by
        have h' := Sigma.mk.inj (Option.some.inj h)
        exact eq_of_heq h'.2
    rintro (_ | ⟨a, o⟩) (_ | ⟨b, o'⟩) ⟨x, hx, hx'⟩
    · rfl
    · exfalso
      have h2 := (rootLabel_toExtensiveForm_some j child b o').symm.trans hx'
      obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.1 h2
      have h := congrArg Sigma.snd (hy.trans (Option.some.inj hx).symm)
      cases h
    · exfalso
      have h1 := (rootLabel_toExtensiveForm_some j child a o).symm.trans hx
      obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.1 h1
      have h := congrArg Sigma.snd (hy.trans (Option.some.inj hx').symm)
      cases h
    · have hab : a = b := by
        have h1 := (rootLabel_toExtensiveForm_some j child a o).symm.trans hx
        have h2 := (rootLabel_toExtensiveForm_some j child b o').symm.trans hx'
        obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.1 h1
        obtain ⟨y', -, hy'⟩ := Option.map_eq_some_iff.1 h2
        have h := Option.some.inj (congrArg Sigma.snd (hy.trans hy'.symm))
        exact congrArg Sigma.fst h
      subst hab
      rw [hrel a o o' ⟨x, hx, hx'⟩]

/-- Every occurrence of the embedded tree is a subgame root. -/
theorem isSubgameRoot_toExtensiveForm (t : PerfectInfoGame ι) (r : t.toExtensiveForm.Occurrence) :
    t.toExtensiveForm.IsSubgameRoot r :=
  (isPerfectInformation_toExtensiveForm t).isSubgameRoot r

end PerfectInfoGame

end MathlibExt.GameTheory
