/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.ActionLogic

/-!
# Cut admissibility in infinitary action logic

This module proves cut admissibility for ACTω with ordered, possibly empty antecedents.
The proof uses induction on the cut formula's size and on the well-founded derivations.
Principal star cuts substitute the finite right-star blocks into the matching left-star premise.

Source: S. Kuznetsov, “Action Logic is Undecidable” (doi:10.1145/3445810). Page references are to
the [author's version](https://arxiv.org/abs/1912.11273v1).
-/

@[expose] public section

namespace MathlibExt.ActionLogic

universe u

private inductive Splice {V : Type u} (a : Formula V true) (P : List (Formula V true)) :
    List (Formula V true) → List (Formula V true) → Prop where
  | here (Δ) : Splice a P (a :: Δ) (P ++ Δ)
  | there (b) {Q R} : Splice a P Q R → Splice a P (b :: Q) (b :: R)
private theorem splice_left {V : Type u} {a : Formula V true} {P Q R}
    (h : Splice a P Q R) (Γ) : Splice a P (Γ ++ Q) (Γ ++ R) := by
  induction Γ with
  | nil => exact h
  | cons b Γ ih => exact .there b ih
private theorem splice_right {V : Type u} {a : Formula V true} {P Q R}
    (h : Splice a P Q R) (Δ) : Splice a P (Q ++ Δ) (R ++ Δ) := by
  induction h with
  | here D => simpa [List.append_assoc] using Splice.here (a := a) (P := P) (D ++ Δ)
  | there b h ih => exact .there b ih
private theorem splice_append {V : Type u} {a : Formula V true} {P Γ Δ R}
    (h : Splice a P (Γ ++ Δ) R) :
    (∃ Γ', Splice a P Γ Γ' ∧ R = Γ' ++ Δ) ∨
      (∃ Δ', Splice a P Δ Δ' ∧ R = Γ ++ Δ') := by
  induction Γ generalizing R with
  | nil => exact Or.inr ⟨R, h, rfl⟩
  | cons b Γ ih =>
    cases h with
    | here D => exact Or.inl ⟨P ++ Γ, .here Γ, by simp [List.append_assoc]⟩
    | there b h =>
      rcases ih h with ⟨Γ', hh, rfl⟩ | ⟨Δ', hh, rfl⟩
      · exact Or.inl ⟨b :: Γ', .there b hh, rfl⟩
      · exact Or.inr ⟨Δ', hh, rfl⟩
private theorem splice_nil {V : Type u} {a : Formula V true} {P R}
    (h : Splice a P [] R) : False := by cases h
private theorem splice_context {V : Type u} {a : Formula V true} {P}
    (Γ Δ) : Splice a P (Γ ++ a :: Δ) (Γ ++ P ++ Δ) := by
  simpa [List.append_assoc] using splice_left (Splice.here (a := a) (P := P) Δ) Γ

private theorem omega_induction {V : Type u}
    (motive : List (Formula V true) → Formula V true → Prop)
    (ax : ∀ (a), motive [a] a)
    (zeroL : ∀ {Γ Δ c}, motive (Γ ++ .zero :: Δ) c)
    (oneR : motive [] .one)
    (oneL : ∀ {Γ Δ c}, Derives .omega (Γ ++ Δ) c → motive (Γ ++ Δ) c → motive (Γ ++ .one :: Δ) c)
    (mulL : ∀ {Γ Δ a b c}, Derives .omega (Γ ++ a :: b :: Δ) c → motive (Γ ++ a :: b :: Δ) c →
      motive (Γ ++ .mul a b :: Δ) c)
    (mulR : ∀ {Γ Δ a b}, Derives .omega Γ a → Derives .omega Δ b → motive Γ a → motive Δ b →
      motive (Γ ++ Δ) (.mul a b))
    (underL : ∀ {Γ Δ P a b c}, Derives .omega P a → Derives .omega (Γ ++ b :: Δ) c → motive P a →
      motive (Γ ++ b :: Δ) c → motive (Γ ++ P ++ .under a b :: Δ) c)
    (underR : ∀ {P a b}, Derives .omega (a :: P) b → motive (a :: P) b → motive P (.under a b))
    (overL : ∀ {Γ Δ P a b c}, Derives .omega P a → Derives .omega (Γ ++ b :: Δ) c → motive P a →
      motive (Γ ++ b :: Δ) c → motive (Γ ++ [.over b a] ++ P ++ Δ) c)
    (overR : ∀ {P a b}, Derives .omega (P ++ [a]) b → motive (P ++ [a]) b → motive P (.over b a))
    (meetL₁ : ∀ {Γ Δ a b c}, Derives .omega (Γ ++ a :: Δ) c → motive (Γ ++ a :: Δ) c →
      motive (Γ ++ .meet a b :: Δ) c)
    (meetL₂ : ∀ {Γ Δ a b c}, Derives .omega (Γ ++ b :: Δ) c → motive (Γ ++ b :: Δ) c →
      motive (Γ ++ .meet a b :: Δ) c)
    (meetR : ∀ {Γ a b}, Derives .omega Γ a → Derives .omega Γ b → motive Γ a → motive Γ b →
      motive Γ (.meet a b))
    (joinL : ∀ {Γ Δ a b c}, Derives .omega (Γ ++ a :: Δ) c → Derives .omega (Γ ++ b :: Δ) c →
      motive (Γ ++ a :: Δ) c → motive (Γ ++ b :: Δ) c → motive (Γ ++ .join a b :: Δ) c)
    (joinR₁ : ∀ {Γ a b}, Derives .omega Γ a → motive Γ a → motive Γ (.join a b))
    (joinR₂ : ∀ {Γ a b}, Derives .omega Γ b → motive Γ b → motive Γ (.join a b))
    (omegaL : ∀ {Γ Δ a c}, (∀ n : ℕ, Derives .omega (Γ ++ List.replicate n a ++ Δ) c) →
      (∀ n : ℕ, motive (Γ ++ List.replicate n a ++ Δ) c) → motive (Γ ++ a.star :: Δ) c)
    (omegaR : ∀ {blocks : List (List (Formula V true))} {a}, (∀ P ∈ blocks, Derives .omega P a) →
      (∀ P ∈ blocks, motive P a) → motive blocks.flatten a.star)
    {Γ : List (Formula V true)} {a} (h : Derives .omega Γ a) : motive Γ a := by
  have general {s : System} {Γ : List (Formula V s.hasStar)} {a}
      (h : Derives s Γ a) : (match s with | .omega => motive Γ a | _ => True) := by
    induction h with
    | @ax s a => cases s <;> first | trivial | exact ax a
    | @zeroL s _ _ _  => cases s <;> first | trivial | exact zeroL
    | @oneR s  => cases s with
      | malc => trivial
      | act => trivial
      | omega => exact oneR
    | @oneL s _ _ _ d ih => cases s <;> first | trivial | exact oneL d ih
    | @mulL s _ _ _ _ _ d ih => cases s <;> first | trivial | exact mulL d ih
    | @mulR s _ _ _ _ d e ih ij => cases s <;> first | trivial | exact mulR d e ih ij
    | @underL s _ _ _ _ _ _ d e ih ij => cases s <;> first | trivial | exact underL d e ih ij
    | @underR s _ _ _ d ih => cases s <;> first | trivial | exact underR d ih
    | @overL s _ _ _ _ _ _ d e ih ij => cases s <;> first | trivial | exact overL d e ih ij
    | @overR s _ _ _ d ih => cases s <;> first | trivial | exact overR d ih
    | @meetL₁ s _ _ _ _ _ d ih => cases s <;> first | trivial | exact meetL₁ d ih
    | @meetL₂ s _ _ _ _ _ d ih => cases s <;> first | trivial | exact meetL₂ d ih
    | @meetR s _ _ _ d e ih ij => cases s <;> first | trivial | exact meetR d e ih ij
    | @joinL s _ _ _ _ _ d e ih ij => cases s <;> first | trivial | exact joinL d e ih ij
    | @joinR₁ s _ _ _ d ih => cases s <;> first | trivial | exact joinR₁ d ih
    | @joinR₂ s _ _ _ d ih => cases s <;> first | trivial | exact joinR₂ d ih
    | omegaL d ih => exact omegaL d ih
    | omegaR d ih => exact omegaR d ih
    | cut => trivial
    | starL => trivial
    | starR₀ => trivial
    | starR => trivial
  exact general h
private structure Principal {V : Type u} (a : Formula V true)
    (P : List (Formula V true)) : Prop where
  zero : a = .zero → ∀ Γ Δ c, Derives .omega (Γ ++ P ++ Δ) c
  one : a = .one → ∀ Γ Δ c, Derives .omega (Γ ++ Δ) c → Derives .omega (Γ ++ P ++ Δ) c
  mul : ∀ b d, a = .mul b d → ∀ Γ Δ c, Derives .omega (Γ ++ b :: d :: Δ) c →
    Derives .omega (Γ ++ P ++ Δ) c
  under : ∀ b d, a = .under b d → ∀ Γ Δ Q c, Derives .omega Q b →
    Derives .omega (Γ ++ d :: Δ) c → Derives .omega (Γ ++ Q ++ P ++ Δ) c
  over : ∀ d b, a = .over d b → ∀ Γ Δ Q c, Derives .omega Q b →
    Derives .omega (Γ ++ d :: Δ) c → Derives .omega (Γ ++ P ++ Q ++ Δ) c
  meet₁ : ∀ b d, a = .meet b d → ∀ Γ Δ c, Derives .omega (Γ ++ b :: Δ) c →
    Derives .omega (Γ ++ P ++ Δ) c
  meet₂ : ∀ b d, a = .meet b d → ∀ Γ Δ c, Derives .omega (Γ ++ d :: Δ) c →
    Derives .omega (Γ ++ P ++ Δ) c
  join : ∀ b d, a = .join b d → ∀ Γ Δ c, Derives .omega (Γ ++ b :: Δ) c →
    Derives .omega (Γ ++ d :: Δ) c → Derives .omega (Γ ++ P ++ Δ) c
  star : ∀ b, a = .star b → ∀ Γ Δ c,
    (∀ n, Derives .omega (Γ ++ List.replicate n b ++ Δ) c) →
    Derives .omega (Γ ++ P ++ Δ) c
private theorem splice_flatten {V : Type u} {a b : Formula V true} {P R}
    {blocks : List (List (Formula V true))}
    (h : Splice a P blocks.flatten R) (d : ∀ Q ∈ blocks, Derives .omega Q b)
    (ih : ∀ Q ∈ blocks, ∀ R, Splice a P Q R → Derives .omega R b) :
    ∃ blocks' : List (List (Formula V true)), R = blocks'.flatten ∧
      ∀ Q ∈ blocks', Derives .omega Q b := by
  induction blocks generalizing R with
  | nil => exact (splice_nil h).elim
  | cons Q blocks rec =>
    rcases splice_append h with ⟨Q', hh, rfl⟩ | ⟨R', hh, rfl⟩
    · refine ⟨Q' :: blocks, rfl, ?_⟩
      intro T hT
      rcases List.mem_cons.mp hT with hT | hT
      · subst T
        exact ih Q (by simp) Q' hh
      · exact d T (by simp [hT])
    · obtain ⟨blocks', rfl, hd⟩ := rec hh (fun T hT => d T (by simp [hT]))
        (fun T hT => ih T (by simp [hT]))
      refine ⟨Q :: blocks', rfl, ?_⟩
      intro T hT
      rcases List.mem_cons.mp hT with hT | hT
      · subst T
        exact d Q (by simp)
      · exact hd T hT
private theorem cut_principal {V : Type u} {a : Formula V true} {P}
    (hp : Derives .omega P a) (root : Principal a P) {Q c}
    (d : Derives .omega Q c) : ∀ R, Splice a P Q R → Derives .omega R c := by
  apply omega_induction (motive := fun Q c => ∀ R, Splice a P Q R → Derives .omega R c) (h := d)
  case ax =>
    intro b R h
    cases h with
    | here => simpa using hp
    | there b h => exact (splice_nil h).elim
  case zeroL =>
    intro Γ Δ c R h
    rcases splice_append h with ⟨Γ', hh, rfl⟩ | ⟨R', hh, rfl⟩
    · exact .zeroL
    · cases hh with
      | here => simpa [List.append_assoc] using root.zero rfl Γ Δ c
      | there b hh => exact .zeroL
  case oneR =>
    intro R h
    exact (splice_nil h).elim
  case oneL =>
    intro Γ Δ c d ih R h
    rcases splice_append h with ⟨Γ', hh, rfl⟩ | ⟨R', hh, rfl⟩
    · exact .oneL (ih _ (splice_right hh Δ))
    · cases hh with
      | here => simpa [List.append_assoc] using root.one rfl Γ Δ c d
      | there b hh => exact .oneL (ih _ (splice_left hh Γ))
  case mulL =>
    intro Γ Δ b e c d ih R h
    rcases splice_append h with ⟨Γ', hh, rfl⟩ | ⟨R', hh, rfl⟩
    · exact .mulL (ih _ (splice_right hh (b :: e :: Δ)))
    · cases hh with
      | here => simpa [List.append_assoc] using root.mul b e rfl Γ Δ c d
      | there x hh => exact .mulL (ih _ (splice_left (.there b (.there e hh)) Γ))
  case mulR =>
    intro Γ Δ b e d f ih ij R h
    rcases splice_append h with ⟨Γ', hh, rfl⟩ | ⟨Δ', hh, rfl⟩
    · exact .mulR (ih _ hh) f
    · exact .mulR d (ij _ hh)
  case underL =>
    intro Γ Δ Q b e c d f ih ij R h
    rcases splice_append h with ⟨S, hh, rfl⟩ | ⟨R', hh, rfl⟩
    · rcases splice_append hh with ⟨Γ', hΓ, rfl⟩ | ⟨Q', hQ, rfl⟩
      · exact .underL d (ij _ (splice_right hΓ (e :: Δ)))
      · exact .underL (ih _ hQ) f
    · cases hh with
      | here => simpa [List.append_assoc] using root.under b e rfl Γ Δ Q c d f
      | there x hh => exact .underL d (ij _ (splice_left (.there e hh) Γ))
  case underR =>
    intro Q b e d ih R h
    exact .underR (ih _ (.there b h))
  case overL =>
    intro Γ Δ Q b e c d f ih ij R h
    have h' : Splice a P (Γ ++ (.over e b :: (Q ++ Δ))) R := by
      simpa [List.append_assoc] using h
    rcases splice_append h' with ⟨Γ', hh, rfl⟩ | ⟨R', hh, rfl⟩
    · simpa [List.append_assoc] using
        (Derives.overL d (ij _ (splice_right hh (e :: Δ))))
    · cases hh with
      | here => simpa [List.append_assoc] using root.over e b rfl Γ Δ Q c d f
      | there x hh =>
        rcases splice_append hh with ⟨Q', hQ, rfl⟩ | ⟨Δ', hΔ, rfl⟩
        · simpa [List.append_assoc] using Derives.overL (ih _ hQ) f
        · simpa [List.append_assoc] using
            (Derives.overL d (ij _ (splice_left (.there e hΔ) Γ)))
  case overR =>
    intro Q b e d ih R h
    exact .overR (ih _ (splice_right h [b]))
  case meetL₁ =>
    intro Γ Δ b e c d ih R h
    rcases splice_append h with ⟨Γ', hh, rfl⟩ | ⟨R', hh, rfl⟩
    · exact .meetL₁ (ih _ (splice_right hh (b :: Δ)))
    · cases hh with
      | here => simpa [List.append_assoc] using root.meet₁ b e rfl Γ Δ c d
      | there x hh => exact .meetL₁ (ih _ (splice_left (.there b hh) Γ))
  case meetL₂ =>
    intro Γ Δ b e c d ih R h
    rcases splice_append h with ⟨Γ', hh, rfl⟩ | ⟨R', hh, rfl⟩
    · exact .meetL₂ (ih _ (splice_right hh (e :: Δ)))
    · cases hh with
      | here => simpa [List.append_assoc] using root.meet₂ b e rfl Γ Δ c d
      | there x hh => exact .meetL₂ (ih _ (splice_left (.there e hh) Γ))
  case meetR =>
    intro Γ b e d f ih ij R h
    exact .meetR (ih _ h) (ij _ h)
  case joinL =>
    intro Γ Δ b e c d f ih ij R h
    rcases splice_append h with ⟨Γ', hh, rfl⟩ | ⟨R', hh, rfl⟩
    · exact .joinL (ih _ (splice_right hh (b :: Δ))) (ij _ (splice_right hh (e :: Δ)))
    · cases hh with
      | here => simpa [List.append_assoc] using root.join b e rfl Γ Δ c d f
      | there x hh =>
          exact .joinL (ih _ (splice_left (.there b hh) Γ))
            (ij _ (splice_left (.there e hh) Γ))
  case joinR₁ =>
    intro Γ b e d ih R h
    exact .joinR₁ (ih _ h)
  case joinR₂ =>
    intro Γ b e d ih R h
    exact .joinR₂ (ih _ h)
  case omegaL =>
    intro Γ Δ b c d ih R h
    rcases splice_append h with ⟨Γ', hh, rfl⟩ | ⟨R', hh, rfl⟩
    · exact .omegaL (fun n => ih n _ (by
        simpa [List.append_assoc] using splice_right hh (List.replicate n b ++ Δ)))
    · cases hh with
      | here => simpa [List.append_assoc] using root.star b rfl Γ Δ c d
      | there x hh =>
          exact .omegaL (fun n => ih n _ (by
            simpa [List.append_assoc] using splice_left (splice_left hh (List.replicate n b)) Γ))
  case omegaR =>
    intro blocks b d ih R h
    obtain ⟨blocks', rfl, hd⟩ := splice_flatten h d ih
    exact .omegaR hd
private def Cuts {V : Type u} (a : Formula V true) (P : List (Formula V true)) : Prop :=
  ∀ {Γ Δ c}, Derives .omega (Γ ++ a :: Δ) c → Derives .omega (Γ ++ P ++ Δ) c
private theorem cut_context {V : Type u} {a : Formula V true} {P}
    (hp : Derives .omega P a) (root : Principal a P) : Cuts a P := by
  intro Γ Δ c d
  exact cut_principal hp root d _ (splice_context Γ Δ)
private theorem cut_blocks {V : Type u} {b : Formula V true}
    (cut : ∀ Q, Derives .omega Q b → Cuts b Q)
    (blocks : List (List (Formula V true))) (hd : ∀ Q ∈ blocks, Derives .omega Q b)
    {Γ Δ c} (d : Derives .omega (Γ ++ List.replicate blocks.length b ++ Δ) c) :
    Derives .omega (Γ ++ blocks.flatten ++ Δ) c := by
  induction blocks generalizing Γ with
  | nil => simpa using d
  | cons Q blocks ih =>
    have first := cut Q (hd Q (by simp)) (Γ := Γ)
      (Δ := List.replicate blocks.length b ++ Δ) (by
        simpa [List.replicate_succ, List.append_assoc] using d)
    have rest := ih (fun T hT => hd T (by simp [hT])) (Γ := Γ ++ Q)
      (by simpa [List.append_assoc] using first)
    simpa [List.append_assoc] using rest
private theorem cut_size {V : Type u} (n : ℕ) :
    ∀ {P : List (Formula V true)} {a}, sizeOf a = n → Derives .omega P a → Cuts a P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have lower {b : Formula V true} {Q} (hb : sizeOf b < n) (d : Derives .omega Q b) :
        Cuts b Q := ih (sizeOf b) hb rfl d
    have result {P : List (Formula V true)} {a} (hp : Derives .omega P a) :
        sizeOf a = n → Cuts a P := by
      apply omega_induction (motive := fun P a => sizeOf a = n → Cuts a P) (h := hp)
      case ax =>
        intro a hn Γ Δ c d
        simpa using d
      case zeroL =>
        intro G D a hn Γ Δ c d
        simpa [List.append_assoc] using
          (Derives.zeroL (s := .omega) (Γ := Γ ++ G) (Δ := D ++ Δ) (c := c))
      case oneL =>
        intro G D a d id hn Γ Δ c h
        simpa [List.append_assoc] using
          (Derives.oneL (Γ := Γ ++ G) (Δ := D ++ Δ) (by
            simpa [List.append_assoc] using id hn h))
      case mulL =>
        intro G D b e a d id hn Γ Δ c h
        simpa [List.append_assoc] using
          (Derives.mulL (Γ := Γ ++ G) (Δ := D ++ Δ) (by
            simpa [List.append_assoc] using id hn h))
      case underL =>
        intro G D Q b e a d f id iff hn Γ Δ c h
        simpa [List.append_assoc] using
          (Derives.underL d (Γ := Γ ++ G) (Δ := D ++ Δ) (by
            simpa [List.append_assoc] using iff hn h))
      case overL =>
        intro G D Q b e a d f id iff hn Γ Δ c h
        simpa [List.append_assoc] using
          (Derives.overL d (Γ := Γ ++ G) (Δ := D ++ Δ) (by
            simpa [List.append_assoc] using iff hn h))
      case meetL₁ =>
        intro G D b e a d id hn Γ Δ c h
        simpa [List.append_assoc] using
          (Derives.meetL₁ (Γ := Γ ++ G) (Δ := D ++ Δ) (by
            simpa [List.append_assoc] using id hn h))
      case meetL₂ =>
        intro G D b e a d id hn Γ Δ c h
        simpa [List.append_assoc] using
          (Derives.meetL₂ (Γ := Γ ++ G) (Δ := D ++ Δ) (by
            simpa [List.append_assoc] using id hn h))
      case joinL =>
        intro G D b e a d f id iff hn Γ Δ c h
        simpa [List.append_assoc] using
          (Derives.joinL (Γ := Γ ++ G) (Δ := D ++ Δ)
            (by simpa [List.append_assoc] using id hn h)
            (by simpa [List.append_assoc] using iff hn h))
      case omegaL =>
        intro G D b a d id hn Γ Δ c h
        simpa [List.append_assoc] using
          (Derives.omegaL (Γ := Γ ++ G) (Δ := D ++ Δ)
            (fun k => by simpa [List.append_assoc] using id k hn h))
      case oneR =>
        intro hn
        apply cut_context Derives.oneR
        refine {
          zero := by intro he; cases he
          one := ?_
          mul := by intro x y he; cases he
          under := by intro x y he; cases he
          over := by intro x y he; cases he
          meet₁ := by intro x y he; cases he
          meet₂ := by intro x y he; cases he
          join := by intro x y he; cases he
          star := by intro x he; cases he }
        · intro he Γ Δ c h
          simpa using h
      case mulR =>
        intro L Q b e d f id iff hn
        have cb : Cuts b L := lower (b := b) (by rw [← hn]; simp; omega) d
        have ce : Cuts e Q := lower (b := e) (by rw [← hn]; simp; omega) f
        apply cut_context (Derives.mulR d f)
        refine {
          zero := by intro he; cases he
          one := by intro he; cases he
          mul := ?_
          under := by intro x y he; cases he
          over := by intro x y he; cases he
          meet₁ := by intro x y he; cases he
          meet₂ := by intro x y he; cases he
          join := by intro x y he; cases he
          star := by intro x he; cases he }
        · intro x y he
          cases he
          intro Γ Δ c h
          have first := cb (Γ := Γ) (Δ := e :: Δ) h
          simpa [List.append_assoc] using
            ce (Γ := Γ ++ L) (Δ := Δ) (by simpa [List.append_assoc] using first)
      case underR =>
        intro Q b e d id hn
        have cb : ∀ {T}, Derives .omega T b → Cuts b T :=
          lower (b := b) (by rw [← hn]; simp; omega)
        have ce : ∀ {T}, Derives .omega T e → Cuts e T :=
          lower (b := e) (by rw [← hn]; simp; omega)
        apply cut_context (Derives.underR d)
        refine {
          zero := by intro he; cases he
          one := by intro he; cases he
          mul := by intro x y he; cases he
          under := ?_
          over := by intro x y he; cases he
          meet₁ := by intro x y he; cases he
          meet₂ := by intro x y he; cases he
          join := by intro x y he; cases he
          star := by intro x he; cases he }
        · intro x y he
          cases he
          intro Γ Δ T c ht h
          have body : Derives .omega (T ++ Q) e := cb ht (Γ := []) (Δ := Q) d
          simpa [List.append_assoc] using ce body h
      case overR =>
        intro Q b e d id hn
        have cb : ∀ {T}, Derives .omega T b → Cuts b T :=
          lower (b := b) (by rw [← hn]; simp; omega)
        have ce : ∀ {T}, Derives .omega T e → Cuts e T :=
          lower (b := e) (by rw [← hn]; simp; omega)
        apply cut_context (Derives.overR d)
        refine {
          zero := by intro he; cases he
          one := by intro he; cases he
          mul := by intro x y he; cases he
          under := by intro x y he; cases he
          over := ?_
          meet₁ := by intro x y he; cases he
          meet₂ := by intro x y he; cases he
          join := by intro x y he; cases he
          star := by intro x he; cases he }
        · intro x y he
          cases he
          intro Γ Δ T c ht h
          have body : Derives .omega (Q ++ T) e := by
            simpa using cb ht (Γ := Q) (Δ := []) (by simpa using d)
          simpa [List.append_assoc] using ce body h
      case meetR =>
        intro Q b e d f id iff hn
        have cb : Cuts b Q := lower (b := b) (by rw [← hn]; simp; omega) d
        have ce : Cuts e Q := lower (b := e) (by rw [← hn]; simp; omega) f
        apply cut_context (Derives.meetR d f)
        refine {
          zero := by intro he; cases he
          one := by intro he; cases he
          mul := by intro x y he; cases he
          under := by intro x y he; cases he
          over := by intro x y he; cases he
          meet₁ := ?_
          meet₂ := ?_
          join := by intro x y he; cases he
          star := by intro x he; cases he }
        · intro x y he
          cases he
          intro Γ Δ c h
          exact cb h
        · intro x y he
          cases he
          intro Γ Δ c h
          exact ce h
      case joinR₁ =>
        intro Q b e d id hn
        have cb : Cuts b Q := lower (b := b) (by rw [← hn]; simp; omega) d
        apply cut_context (Derives.joinR₁ d)
        refine {
          zero := by intro he; cases he
          one := by intro he; cases he
          mul := by intro x y he; cases he
          under := by intro x y he; cases he
          over := by intro x y he; cases he
          meet₁ := by intro x y he; cases he
          meet₂ := by intro x y he; cases he
          join := ?_
          star := by intro x he; cases he }
        · intro x y he
          cases he
          intro Γ Δ c h k
          exact cb h
      case joinR₂ =>
        intro Q b e d id hn
        have cb : Cuts e Q := lower (b := e) (by rw [← hn]; simp; omega) d
        apply cut_context (Derives.joinR₂ d)
        refine {
          zero := by intro he; cases he
          one := by intro he; cases he
          mul := by intro x y he; cases he
          under := by intro x y he; cases he
          over := by intro x y he; cases he
          meet₁ := by intro x y he; cases he
          meet₂ := by intro x y he; cases he
          join := ?_
          star := by intro x he; cases he }
        · intro x y he
          cases he
          intro Γ Δ c h k
          exact cb k
      case omegaR =>
        intro blocks b d id hn
        have cb : ∀ {T}, Derives .omega T b → Cuts b T :=
          lower (b := b) (by rw [← hn]; simp)
        apply cut_context (Derives.omegaR d)
        refine {
          zero := by intro he; cases he
          one := by intro he; cases he
          mul := by intro x y he; cases he
          under := by intro x y he; cases he
          over := by intro x y he; cases he
          meet₁ := by intro x y he; cases he
          meet₂ := by intro x y he; cases he
          join := by intro x y he; cases he
          star := ?_ }
        · intro x he
          cases he
          intro Γ Δ c h
          exact cut_blocks (fun Q d => cb d) blocks d (h blocks.length)
    intro P a hn hp
    exact result hp hn

variable {V : Type u}

/-- **Admissibility of cut in ACTω.** If `P ⊢ a` and `Γ, a, Δ ⊢ c` are derivable in ACTω,
then `Γ, P, Δ ⊢ c` is derivable there without a primitive cut rule. The lists `P`, `Γ`, and `Δ`
may be empty; insertion preserves their order. Kuznetsov, “Action Logic is Undecidable”, §1.2,
p. 5, credits E. Palka, “An infinitary sequent system for the equational theory of ∗-continuous
action lattices”, *Fundamenta Informaticae* 78(2), 2007, pp. 295–309. -/
public theorem omega_cut {Γ Δ P : List (Formula V true)} {a c} :
    Derives .omega P a → Derives .omega (Γ ++ a :: Δ) c → Derives .omega (Γ ++ P ++ Δ) c := by
  intro hp hc
  exact cut_size (sizeOf a) rfl hp hc

end MathlibExt.ActionLogic
