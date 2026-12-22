/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.LTL.OmegaWord

/-!
# Renaming the atoms of an LTL formula

`Cslib.LTL.Formula.map f φ` replaces every atom `a` of the LTL formula `φ` by `f a`, and
`Cslib.LTL.Word.satisfies_formula_map` says that an ω-word satisfies the renamed formula exactly
when it satisfies `φ` under the valuation composed with `f`.
-/

@[expose] public section

namespace Cslib.LTL

universe u v w

/-- **Renaming the atoms of an LTL formula.** For a map $f : A \to B$ and an LTL formula
$\varphi$ over $A$, the formula $f(\varphi)$ over $B$ is defined by recursion on $\varphi$: an atom
$a$ becomes the atom $f(a)$, $\top$ stays $\top$, and $f(\neg\varphi) = \neg f(\varphi)$,
$f(\varphi \wedge \psi) = f(\varphi) \wedge f(\psi)$,
$f(\mathbf{X}\,\varphi) = \mathbf{X}\,f(\varphi)$ and
$f(\varphi \mathbin{\mathbf{U}} \psi) = f(\varphi) \mathbin{\mathbf{U}} f(\psi)$.

Source: derived here. -/
def Formula.map {A : Type u} {B : Type v} (f : A → B) : Formula A → Formula B
  | .atom a => .atom (f a)
  | .top => .top
  | .not φ => .not (map f φ)
  | .and φ ψ => .and (map f φ) (map f ψ)
  | .next φ => .next (map f φ)
  | .until φ ψ => .until (map f φ) (map f ψ)

/-- **Satisfaction of a formula with renamed atoms.** Let $f : A \to B$ be a map, $v$ a valuation
of the atoms $B$ on letters, $w$ an ω-word and $\varphi$ an LTL formula over $A$. Then $w$
satisfies $f(\varphi)$ under $v$ if and only if $w$ satisfies $\varphi$ under the valuation that
makes an atom $a$ true at a letter $\sigma$ exactly when $v$ makes $f(a)$ true at $\sigma$.

Source: derived here. -/
theorem Word.satisfies_formula_map {A : Type u} {B : Type v} {Symbol : Type w} (f : A → B)
    {valuation : Symbol → B → Prop} :
    ∀ (φ : Formula A) (w : ωSequence Symbol),
      Satisfies valuation w (φ.map f) ↔ Satisfies (fun σ a => valuation σ (f a)) w φ
  | .atom _, _ => Iff.rfl
  | .top, _ => Iff.rfl
  | .not φ, w => not_congr (satisfies_formula_map f φ w)
  | .and φ ψ, w => and_congr (satisfies_formula_map f φ w) (satisfies_formula_map f ψ w)
  | .next φ, w => satisfies_formula_map f φ w.tail
  | .until φ ψ, w => by
      simp only [Formula.map, Satisfies, satisfies_formula_map f φ, satisfies_formula_map f ψ]

end Cslib.LTL
