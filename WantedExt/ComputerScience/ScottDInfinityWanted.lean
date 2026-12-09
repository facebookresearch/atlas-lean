/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Order.InverseLimitDomain
public import MathlibExt.Order.ScottContinuity.FunctionSpace

@[expose] public section

namespace MathlibExt.Order.ScottDInfinityWanted

open Set Topology Topology.WithScott
open MathlibExt.Order.ScottContinuity.ContinuousLattice

universe u

noncomputable section

/-- Scott-continuous maps, ordered pointwise. -/
abbrev Maps (A B : Type u) [Preorder A] [Preorder B] :=
  {f : A → B // ScottContinuous f}

@[instance_reducible, local instance]
def mapsSupSet (A B : Type u) [CompleteLattice A] [CompleteLattice B] :
    SupSet (Maps A B) where
  sSup s := ⟨sSup (Subtype.val '' s),
    ScottContinuity.FunctionSpace.scottContinuous_sSup (by
      rintro _ ⟨f, _, rfl⟩
      exact f.2)⟩

@[instance_reducible, local instance]
def mapsLattice (A B : Type u) [CompleteLattice A] [CompleteLattice B] :
    CompleteLattice (Maps A B) :=
  completeLatticeOfSup _ fun s =>
    ⟨fun f hf => le_sSup (s := Subtype.val '' s) ⟨f, hf, rfl⟩,
      fun g hg => sSup_le (s := Subtype.val '' s) (by
        rintro _ ⟨f, hf, rfl⟩
        exact hg hf)⟩

theorem maps_sSup_apply (A B : Type u) [CompleteLattice A] [CompleteLattice B]
    (s : Set (Maps A B)) (x : A) :
    (sSup s).1 x = sSup ((fun f : Maps A B => f.1 x) '' s) := by
  change (sSup (Subtype.val '' s)) x = _
  simp only [sSup_image, iSup_apply]

/-- Pre- and post-composition on Scott-continuous function spaces. -/
def composeMap (A B X Y : Type u) [CompleteLattice A] [CompleteLattice B]
    [CompleteLattice X] [CompleteLattice Y] (out : Maps B Y) (arg : Maps X A) :
    Maps (Maps A B) (Maps X Y) := by
  let c (f : Maps A B) : Maps X Y :=
    ⟨out.1 ∘ f.1 ∘ arg.1, (arg.2.comp f.2).comp out.2⟩
  refine ⟨c, ScottContinuous.of_map_sSup ?_⟩
  intro s hne hd
  apply Subtype.ext
  funext x
  have he : DirectedOn (· ≤ ·) ((fun f : Maps A B => f.1 (arg.1 x)) '' s) := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    obtain ⟨h, hh, hfh, hgh⟩ := hd f hf g hg
    exact ⟨h.1 (arg.1 x), ⟨h, hh, rfl⟩, hfh _, hgh _⟩
  change out.1 ((sSup s).1 (arg.1 x)) = (sSup (c '' s)).1 x
  rw [maps_sSup_apply, maps_sSup_apply,
    out.2.map_sSup (hne.image _) he]
  simp only [← Set.image_comp]
  rfl

/-- A Scott-continuous embedding-projection pair. -/
structure ProjectionPair (A B : Type u) [CompleteLattice A] [CompleteLattice B] where
  emb : Maps A B
  proj : Maps B A
  retract (x : A) : proj.1 (emb.1 x) = x
  approx (y : B) : emb.1 (proj.1 y) ≤ y

/-- Scott's lifted pair: conjugate by the preceding embedding and projection. -/
def ProjectionPair.lift (A B : Type u) [CompleteLattice A] [CompleteLattice B]
    (q : ProjectionPair A B) : ProjectionPair (Maps A A) (Maps B B) where
  emb := composeMap A A B B q.emb q.proj
  proj := composeMap B B A A q.proj q.emb
  retract f := Subtype.ext (funext fun x => by
    change q.proj.1 (q.emb.1 (f.1 (q.proj.1 (q.emb.1 x)))) = f.1 x
    rw [q.retract, q.retract])
  approx g x := (q.approx _).trans (g.2.monotone (q.approx x))

/-- A lattice together with its carrier, for iterating the function-space construction. -/
structure Stage where
  carrier : Type u
  lattice : CompleteLattice carrier

attribute [local instance] Stage.lattice

/-- The tower `D₀ = A`, `Dₙ₊₁ = [Dₙ → Dₙ]`. -/
def stage (A : Type u) [CompleteLattice A] : ℕ → Stage.{u}
  | 0 => ⟨A, inferInstance⟩
  | n + 1 => ⟨Maps (stage A n).carrier (stage A n).carrier, inferInstance⟩

abbrev Level (A : Type u) [CompleteLattice A] (n : ℕ) := (stage A n).carrier

/-- Iterate the lift of the chosen initial pair. -/
def link (A : Type u) [CompleteLattice A] (q : ProjectionPair A (Maps A A)) :
    (n : ℕ) → ProjectionPair (Level A n) (Level A (n + 1))
  | 0 => q
  | n + 1 => ProjectionPair.lift _ _ (link A q n)

/-- Coherent sequences in the specified lifted tower, with pointwise order. -/
abbrev Limit (A : Type u) [CompleteLattice A] (q : ProjectionPair A (Maps A A)) :=
  {x : (n : ℕ) → Level A n // ∀ n, (link A q n).proj.1 (x (n + 1)) = x n}

/-- The coordinate projection from the inverse limit. -/
def coord (A : Type u) [CompleteLattice A] (q : ProjectionPair A (Maps A A))
    (n : ℕ) (x : Limit A q) : Level A n := x.1 n

/-- **Scott's `D∞` function-space isomorphism for a chosen lifted system.** Starting with a
continuous lattice `A` and any Scott-continuous projection pair `q : A ⇄ [A → A]`, its
recursively lifted tower has a continuous-lattice inverse limit in the pointwise order.
Every stage is a Scott-continuous projection of this limit. There are an order isomorphism
and a homeomorphism for the Scott topologies between the limit and its Scott-continuous
self-map space, whose forward and inverse maps are Scott's supremum formulas `F` and `G`.

D. Scott, *Continuous Lattices*, Oxford PRG-7 (1971), Proposition 3.7, Section 4,
Propositions 4.1–4.2 and Theorem 4.4 (including the formulas in its proof).
See also H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, revised edition,
North-Holland (1984). The existence result with only the level-zero projection is proved in
`MathlibExt.Order.InverseLimitDomainWanted.exists_orderIso_scottContinuous_self`. -/
theorem_wanted exists_orderIso_scottContinuous_self_of_projectionPair
    (A : Type u) [CompleteLattice A] (hA : IsContinuousLattice A)
    (q : ProjectionPair A (Maps A A)) :
    ∃ c : CompleteLattice (Limit A q),
      c.toPartialOrder = (inferInstance : PartialOrder (Limit A q)) ∧
      letI := c
      IsContinuousLattice (Limit A q) ∧
      ∃ incl : (n : ℕ) → Maps (Level A n) (Limit A q),
        ∃ proj : (n : ℕ) → Maps (Limit A q) (Level A n),
          (∀ n x, (proj n).1 x = coord A q n x) ∧
          (∀ n a, (proj n).1 ((incl n).1 a) = a) ∧
          (∀ n x, (incl n).1 ((proj n).1 x) ≤ x) ∧
          ∃ e : Limit A q ≃o Maps (Limit A q) (Limit A q),
            ScottContinuous (fun x => e x) ∧
            ScottContinuous (fun f => e.symm f) ∧
            (∀ x y, (e x).1 y =
              ⨆ n, (incl n).1 ((coord A q (n + 1) x).1 ((proj n).1 y))) ∧
            (∀ f, e.symm f =
              ⨆ n, (incl (n + 1)).1
                ⟨(proj n).1 ∘ f.1 ∘ (incl n).1,
                  ((incl n).2.comp f.2).comp (proj n).2⟩) ∧
            ∃ h : WithScott (Limit A q) ≃ₜ WithScott (Maps (Limit A q) (Limit A q)),
              (∀ x, h (toScott x) = toScott (e x)) ∧
              (∀ f, h.symm (toScott f) = toScott (e.symm f))

end

end MathlibExt.Order.ScottDInfinityWanted
