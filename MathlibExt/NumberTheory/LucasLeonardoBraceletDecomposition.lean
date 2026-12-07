/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import MathlibExt.NumberTheory.LeonardoPTilings

/-!
# Decomposing Lucas–Leonardo bracelets

For all natural numbers $p$ and $n$, a bracelet is either a single first tile or a
shorter bracelet with a square or $p$-mino appended. The length-one, phased, and long
single tiles are available only at the corresponding board sizes. In this model the
zero board has no bracelets, and the decomposition gives finiteness at every size.

## References

* Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo p-Numbers and
  Lucas-Leonardo p-Numbers*, INTEGERS 25 (2025), Article A57, pp. 11–12, Proposition 12.
  https://math.colgate.edu/~integers/z57/z57.pdf
-/

namespace MetaMathlibExt.LucasLeonardoBracelets

public section

private theorem size_pos {p n : ℕ} (x : lucasLeonardoBracelets p n) : 0 < n := by
  rcases x with ⟨⟨f, ts⟩, hf, hsize⟩
  cases f with
  | square | mino | shortTile =>
    simp only [BraceletFirstTile.length] at hsize
    omega
  | longTile c l =>
    have hlong := hf c l rfl
    simp only [BraceletFirstTile.length] at hsize
    omega

/-- **No bracelets on the zero board.** For every natural number $p$, the bracelet set
$B_{p,0}$ is empty in the tile model. -/
instance instIsEmptyZero (p : ℕ) : IsEmpty (lucasLeonardoBracelets p 0) :=
  ⟨fun x ↦ (Nat.lt_irrefl 0) (size_pos x)⟩

private abbrev Single (p n : ℕ) :=
  {_x : Unit // n = 1} ⊕
    ({_x : Fin (p + 1) // n = p + 1} ⊕
      ({_x : Fin p × Fin (p + 1) // n = p + 1} ⊕ {_x : Fin p // p + 2 ≤ n}))

private abbrev Lone (p n : ℕ) :=
  {f : BraceletFirstTile p // (f, ([] : List Bool)) ∈ lucasLeonardoBracelets p n}

private def singleEquiv (p n : ℕ) : Single p n ≃ Lone p n where
  toFun
    | .inl x => ⟨.square, by simp [lucasLeonardoBracelets, BraceletFirstTile.length, x.property]⟩
    | .inr (.inl x) =>
      ⟨.mino x.val, by simp [lucasLeonardoBracelets, BraceletFirstTile.length, x.property]⟩
    | .inr (.inr (.inl x)) =>
      ⟨.shortTile x.val.1 x.val.2, by
        simp [lucasLeonardoBracelets, BraceletFirstTile.length, x.property]⟩
    | .inr (.inr (.inr x)) =>
      ⟨.longTile x.val n, by simp [lucasLeonardoBracelets, BraceletFirstTile.length, x.property]⟩
  invFun := fun ⟨f, hf⟩ ↦ by
    have hlen : f.length = n := by simpa using hf.2
    cases f with
    | square => exact .inl ⟨(), hlen.symm⟩
    | mino r => exact .inr (.inl ⟨r, hlen.symm⟩)
    | shortTile c r => exact .inr (.inr (.inl ⟨(c, r), hlen.symm⟩))
    | longTile c l =>
      exact .inr (.inr (.inr ⟨c, hlen ▸ hf.1 c l rfl⟩))
  left_inv := by
    rintro (⟨⟨⟩, _⟩ | ⟨r, _⟩ | ⟨⟨c, r⟩, _⟩ | ⟨c, _⟩) <;> rfl
  right_inv := by
    rintro ⟨f, hf⟩
    cases f with
    | square | mino | shortTile => rfl
    | longTile c l =>
      have hlen : l = n := by simpa [BraceletFirstTile.length] using hf.2
      subst l
      rfl

private def appendLast {p n : ℕ} (b : Bool)
    (x : lucasLeonardoBracelets p (n - (if b then p + 1 else 1))) :
    lucasLeonardoBracelets p n := by
  have hpos := size_pos x
  refine ⟨(x.val.1, x.val.2 ++ [b]), x.property.1, ?_⟩
  have hsize := x.property.2
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ← Nat.add_assoc]
      at hpos hsize ⊢ <;> omega

private abbrev Endings (p n : ℕ) :=
  Lone p n ⊕ (lucasLeonardoBracelets p (n - 1) ⊕ lucasLeonardoBracelets p (n - (p + 1)))

private def assemble (p n : ℕ) : Endings p n → lucasLeonardoBracelets p n
  | .inl x => ⟨(x.val, []), x.property⟩
  | .inr (.inl x) => appendLast false x
  | .inr (.inr x) => appendLast true x

private theorem assemble_bijective (p n : ℕ) : Function.Bijective (assemble p n) := by
  constructor
  · intro x y h
    -- Reverse the tails so that their last tiles are compared first.
    have h' := congrArg (fun z : lucasLeonardoBracelets p n ↦ (z.val.1, z.val.2.reverse)) h
    rcases x with ⟨f, hf⟩ | x | x <;> rcases y with ⟨g, hg⟩ | y | y <;>
      simp only [assemble, appendLast, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, Prod.mk.injEq, List.cons.injEq, List.reverse_inj,
        true_and, and_true, reduceCtorEq, false_and, and_false] at h'
    · subst g
      rfl
    · exact congrArg (fun t ↦ Sum.inr (Sum.inl t)) (Subtype.ext (Prod.ext h'.1 h'.2))
    · exact congrArg (fun t ↦ Sum.inr (Sum.inr t)) (Subtype.ext (Prod.ext h'.1 h'.2))
  · rintro ⟨⟨f, ts⟩, h⟩
    rcases List.eq_nil_or_concat' ts with rfl | ⟨us, b, rfl⟩
    · exact ⟨.inl ⟨f, h⟩, rfl⟩
    · have hsize := h.2
      simp only [List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ← Nat.add_assoc] at hsize
      have hx : (f, us) ∈ lucasLeonardoBracelets p (n - (if b then p + 1 else 1)) :=
        ⟨h.1, Nat.eq_sub_of_add_eq hsize⟩
      cases b
      · exact ⟨.inr (.inl ⟨(f, us), hx⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨(f, us), hx⟩), rfl⟩

/-- **Split a bracelet by its final tile.** For every natural number $p$ and board size $n$,
$B_{p,n}$ is in bijection with the disjoint union of single squares ($n=1$), single phased
$p$-minos and colored short $p$-tiles ($n=p+1$), single colored long $p$-tiles ($n\ge p+2$),
and shorter bracelets extended by a final square or $p$-mino (removed lengths $1$ and $p+1$).
The shorter types at truncated index zero are empty. -/
noncomputable def splitLast (p n : ℕ) :
    lucasLeonardoBracelets p n ≃
      ({_x : Unit // n = 1} ⊕
        ({_x : Fin (p + 1) // n = p + 1} ⊕
          ({_x : Fin p × Fin (p + 1) // n = p + 1} ⊕ {_x : Fin p // p + 2 ≤ n}))) ⊕
        (lucasLeonardoBracelets p (n - 1) ⊕ lucasLeonardoBracelets p (n - (p + 1))) :=
  (Equiv.ofBijective (assemble p n) (assemble_bijective p n)).symm.trans
    (Equiv.sumCongr (singleEquiv p n).symm (Equiv.refl _))

/-- **Finiteness of the bracelet set.** For all natural numbers $p$ and $n$, there are finitely
many Lucas–Leonardo bracelets on an $n$-board with parameter $p$. -/
instance instFinite (p n : ℕ) : Finite (lucasLeonardoBracelets p n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · let _ : Fintype (lucasLeonardoBracelets p 0) := Fintype.ofIsEmpty
      infer_instance
    have _ : Finite (lucasLeonardoBracelets p (n - 1)) := ih (n - 1) (by omega)
    have _ : Finite (lucasLeonardoBracelets p (n - (p + 1))) := ih (n - (p + 1)) (by omega)
    exact Finite.of_equiv _ (splitLast p n).symm

end

end MetaMathlibExt.LucasLeonardoBracelets
