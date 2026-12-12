/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings

/-!
# Bipartite Pólya enumeration of alternating blocks in circular DNA

An AT-block is indexed by its starting vertex and the following GC-block by the corresponding
edge of a cyclic polygon. A reflection acts differently on these two indices. Lengths are
positive; the two inventories record total AT and GC length separately.

Source: M. Hillebrand, G. Paterson-Jones, G. Kalosakas and C. Skokos, *Distribution of Base Pair
Alternations in a Periodic DNA Chain: Application of Pólya Counting to a Physical System*,
Regular and Chaotic Dynamics 23 (2018), 135–151. In §2.3, Theorem 1, (2.9), uses a single total
weight; its corollary, (2.12), records the two totals separately. The coefficientwise proof is
private to the block model. The proof of Lemma 4 in §2.5 identifies the positive-length series;
the finite-cutoff identities below are derived here. The dihedral formulas are in §3.
-/

@[expose] public section

set_option autoImplicit false
-- The package enables weak.linter.mathlibStandardSet in its Lake options.
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.BipartitePolyaDNA

open Finset Polynomial

/-- For a permutation `p` of any type `X`, identify each position `i` with `p i`. The resulting
classes include the one-element cycles. Source: Hillebrand et al., §2.3 (cycles in (2.8));
the quotient presentation is used here. -/
private def Cycle {X : Type*} (p : Equiv.Perm X) := Quot (fun i j => p i = j)

/-- The class of a position in the cycle quotient of a permutation. Source: Hillebrand et al.,
§2.3 (cycles in (2.8)); this projection implements that quotient. -/
private def cycleClass {X : Type*} (p : Equiv.Perm X) : X → Cycle p := Quot.mk _

/-- A permutation of a finite type has a finite set of cycles. Derived here from the quotient
presentation of the cycles in Hillebrand et al., §2.3. -/
private instance {X : Type*} [Finite X] (p : Equiv.Perm X) : Finite (Cycle p) :=
  Finite.of_surjective (cycleClass p) (fun q => Quot.inductionOn q fun i => ⟨i, rfl⟩)

private theorem proj_step {X : Type*} (p : Equiv.Perm X) (i : X) :
    cycleClass p (p i) = cycleClass p i :=
  (Quot.sound (r := fun i j => p i = j) (show p i = p i from rfl)).symm

/-- For a permutation of a finite type and one of its cycles, the cycle length is the number
of positions in that class. Source: Hillebrand et al., §2.3, (2.8). -/
private noncomputable def cycleLength {X : Type*} [Finite X] (p : Equiv.Perm X) (q : Cycle p) : ℕ :=
  Nat.card {i // cycleClass p i = q}

/-- For a permutation `p` of a finite type and a natural `k`, the number of its cycles of
length `k`. Applied to the two restrictions of a partition-preserving action this gives the
two cycle counts in Hillebrand et al., §2.3, (2.8). -/
private noncomputable def cycleCount {X : Type*} [Finite X] (p : Equiv.Perm X) (k : ℕ) : ℕ :=
  Nat.card {q : Cycle p // cycleLength p q = k}

/-- For a permutation `p` of a finite type and length-indexed values `v` in a commutative
monoid, multiply one `v k` for each cycle of length `k`, including fixed points. Source:
Hillebrand et al., §2.3, the one-part factor of (2.8). -/
private noncomputable def cycleProduct {X R : Type*} [Finite X] [CommMonoid R]
    (p : Equiv.Perm X) (v : ℕ → R) : R := by
  classical
  let := Fintype.ofFinite (Cycle p)
  exact ∏ q, v (cycleLength p q)

private theorem groupLengths {X : Type*} [Fintype X] {A : Type*} [AddCommMonoid A]
    (p : Equiv.Perm X) (f : Cycle p → A) :
    let := Fintype.ofFinite (Cycle p)
    ∑ i, f (cycleClass p i) = ∑ q, cycleLength p q • f q := by
  classical
  let := Fintype.ofFinite (Cycle p)
  let e := Equiv.sigmaFiberEquiv (cycleClass p)
  rw [← e.sum_comp (fun i => f (cycleClass p i)), Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro q
  change (∑ i : {i // cycleClass p i = q}, f (cycleClass p i.val)) = cycleLength p q • f q
  rw [Fintype.sum_congr _ _ (fun i => congrArg f i.property)]
  simp [cycleLength, Nat.card_eq_fintype_card]

private def fixedEquiv {X A : Type*} (p : Equiv.Perm X) :
    {c : X → A // ∀ i, c (p i) = c i} ≃ (Cycle p → A) where
  toFun c := Quot.lift c.val (by rintro i _ rfl; exact (c.property i).symm)
  invFun c := ⟨fun i => c (cycleClass p i), fun i => congrArg c (proj_step p i)⟩
  left_inv _ := rfl
  right_inv c := funext fun q => Quot.inductionOn q fun _ => rfl

/-- For a finite palette `A` with natural weights `w`, the inventory evaluated at the `k`th
power of the variable is the sum of `X^(k*w c)` over its colors. Source: Hillebrand et al.,
§2.3, (2.9), one palette factor; the finite-palette extension to weight zero is derived here. -/
private noncomputable def inventory {A : Type*} [Fintype A] (w : A → ℕ) (k : ℕ) : ℕ[X] :=
  ∑ c, Polynomial.X ^ (k * w c)

private theorem coeff_sum_monomials {A : Type*} [Fintype A] (w : A → ℕ) (n : ℕ) :
    (∑ c, (Polynomial.X : ℕ[X]) ^ w c).coeff n = Nat.card {c // w c = n} := by
  classical
  simp [Polynomial.coeff_X_pow, Nat.card_eq_fintype_card,
    Fintype.card_subtype, eq_comm]

private theorem fixedCoeff {X A : Type*} [Fintype X] [Fintype A] (p : Equiv.Perm X)
    (w : A → ℕ) (n : ℕ) :
    (cycleProduct p (inventory w)).coeff n =
      Nat.card {c : {f : X → A // ∑ i, w (f i) = n} // ∀ i, c.val (p i) = c.val i} := by
  classical
  let := Fintype.ofFinite (Cycle p)
  let W (f : Cycle p → A) := ∑ q, cycleLength p q * w (f q)
  have hw (f : Cycle p → A) : ∑ i, w (f (cycleClass p i)) = W f := by
    simpa [W, nsmul_eq_mul] using groupLengths p (fun q => w (f q))
  have hprod : cycleProduct p (inventory w) = ∑ f : Cycle p → A, Polynomial.X ^ W f := by
    unfold cycleProduct inventory
    rw [Fintype.prod_sum]
    apply Fintype.sum_congr
    intro f
    rw [← Finset.prod_pow_eq_pow_sum]
  rw [hprod, coeff_sum_monomials]
  apply Nat.card_congr
  let e := fixedEquiv (A := A) p
  refine
    { toFun := fun f => ⟨⟨(e.symm f.val).val, (hw f.val).trans f.property⟩, (e.symm f.val).property⟩
      invFun := fun c => ⟨e ⟨c.val.val, c.property⟩, ?_⟩
      left_inv := fun f => Subtype.ext (e.apply_symm_apply f.val)
      right_inv := fun c => rfl }
  exact (hw _).symm.trans c.val.property

/-- A partition-preserving action on `X ⊕ Y` is specified by two permutation representations
of the same group `G`, one on each part. There is no transitivity or faithfulness assumption.
Source: Hillebrand et al., §2.3, definition of a partition-preserving action. -/
private structure BipartiteAction (G X Y : Type*) [Group G] where
  /-- The representation of `G` on the first part (Hillebrand et al., §2.3). -/
  left : G →* Equiv.Perm X
  /-- The representation of `G` on the second part (Hillebrand et al., §2.3). -/
  right : G →* Equiv.Perm Y

/-- For an action on two parts, the permutation induced by `g` on their disjoint union acts
on each summand by its own representation. Source: Hillebrand et al., §2.3, partition-preserving
action; this is the sum-type realization of the two restrictions. -/
private def BipartiteAction.onSum {G X Y : Type*} [Group G] (D : BipartiteAction G X Y) :
    G →* Equiv.Perm (X ⊕ Y) where
  toFun g := Equiv.sumCongr (D.left g) (D.right g)
  map_one' := by ext (x | y) <;> simp
  map_mul' g h := by ext (x | y) <;> simp

private theorem restrictRep {G X Z : Type*} [Group G] (ρ : G →* Equiv.Perm Z) (j : X → Z)
    (hj : Function.Injective j) (h : ∀ g x, ∃ y, j y = ρ g (j x)) :
    ∃ σ : G →* Equiv.Perm X, ∀ g x, j (σ g x) = ρ g (j x) := by
  classical
  let f (g : G) (x : X) := (h g x).choose
  have hf (g x) : j (f g x) = ρ g (j x) := (h g x).choose_spec
  have h1 (x) : f 1 x = x := hj (by simp [hf])
  have hm (g k x) : f (g*k) x = f g (f k x) := hj (by simp [hf, Equiv.Perm.mul_apply])
  let e (g : G) : Equiv.Perm X :=
    { toFun := f g, invFun := f g⁻¹
      left_inv := fun x => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun x => by rw [← hm, mul_inv_cancel, h1] }
  exact ⟨{ toFun := e, map_one' := Equiv.ext h1,
           map_mul' := fun g k => Equiv.ext (hm g k) }, hf⟩

/-- For any group action by permutations on `X ⊕ Y`, membership in the first part is
preserved in both directions by every group element if and only if the action is the sum
of two permutation representations of that group. Source: Hillebrand et al., §2.3,
definition of a partition-preserving action; the equivalence of representations is derived here. -/
private theorem partitionPreserving_iff {G X Y : Type*} [Group G] (ρ : G →* Equiv.Perm (X ⊕ Y)) :
    (∀ g z, (ρ g z).isLeft = z.isLeft) ↔ ∃ D : BipartiteAction G X Y, D.onSum = ρ := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := restrictRep ρ Sum.inl Sum.inl_injective (fun g x => by
      have hx := h g (.inl x)
      cases he : ρ g (.inl x) with
      | inl y => exact ⟨y,rfl⟩
      | inr y => simp [he] at hx)
    obtain ⟨r, hr⟩ := restrictRep ρ Sum.inr Sum.inr_injective (fun g y => by
      have hy := h g (.inr y)
      cases he : ρ g (.inr y) with
      | inl x => simp [he] at hy
      | inr x => exact ⟨x,rfl⟩)
    refine ⟨⟨l,r⟩, MonoidHom.ext fun g => Equiv.ext fun z => ?_⟩
    cases z with | inl x => exact hl g x | inr y => exact hr g y
  · rintro ⟨D, rfl⟩ g (x | y) <;> rfl

/-- For a finite group acting on two finite position types, evaluate its bipartite cycle index
at two sequences in a commutative rational algebra: average the product of the two cycle
monomials over the group. Source: Hillebrand et al., §2.3, (2.8). -/
private noncomputable def bipartiteCycleIndex {G X Y R : Type*} [Group G] [Fintype G] [Finite X]
    [Finite Y] [CommSemiring R] [Algebra ℚ R] (D : BipartiteAction G X Y) (u v : ℕ → R) : R :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g, cycleProduct (D.left g) u * cycleProduct (D.right g) v

/-- For finite position sets and palettes with natural weights, a valid coloring of
bidegree `(a,b)` assigns the first palette on the first part with total `a`, and independently
the second palette on the second part with total `b`. Source: Hillebrand et al., §2.3,
corollary (2.12); the weight fiber is taken here to state it coefficientwise. -/
private abbrev Colorings (X Y : Type*) [Fintype X] [Fintype Y] {A B : Type*} (u : A → ℕ) (v : B → ℕ)
    (a b : ℕ) := {f : X → A // ∑ i, u (f i) = a} × {f : Y → B // ∑ i, v (f i) = b}

private instance {X Y A B : Type*} [Fintype X] [Fintype Y] [Finite A] [Finite B]
    (u : A → ℕ) (v : B → ℕ) (a b : ℕ) : Finite (Colorings X Y u v a b) := by
  unfold Colorings; infer_instance

/-- Reindex a coloring of prescribed total natural weight by the inverse of a permutation of
its finite position set. Derived here for the valid colorings of Hillebrand et al., §2.3. -/
private def transport {X A : Type*} [Fintype X] {w : A → ℕ} {n : ℕ} (p : Equiv.Perm X)
    (c : {f : X → A // ∑ i, w (f i) = n}) : {f : X → A // ∑ i, w (f i) = n} :=
  ⟨fun i => c.val (p.symm i), (p.symm.sum_comp (fun i => w (c.val i))).trans c.property⟩

/-- For two finite position sets, a group acting separately on them and any two weighted
palettes, inverse reindexing acts on the colorings of prescribed totals. Source: Hillebrand
et al., §2.3, action on valid colorings; preservation of the totals is derived here. -/
@[instance_reducible] private def coloringAction {G X Y A B : Type*} [Group G]
    [Fintype X] [Fintype Y] (D : BipartiteAction G X Y) (u : A → ℕ) (v : B → ℕ) (a b : ℕ) :
    MulAction G (Colorings X Y u v a b) where
  smul g c := (transport (D.left g) c.1, transport (D.right g) c.2)
  one_smul c := by
    change (transport (D.left 1) c.1, transport (D.right 1) c.2) = c
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> simp [transport] <;> rfl
  mul_smul g h c := by
    change (transport (D.left (g*h)) c.1, transport (D.right (g*h)) c.2) =
      (transport (D.left g) (transport (D.left h) c.1),
       transport (D.right g) (transport (D.right h) c.2))
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> simp [transport] <;> rfl

/-- For finite positions with a partition-preserving action of `G`, two palettes, natural
weights and totals `a,b`, the natural cardinality of the orbits of valid colorings of those
totals (zero if infinite). The group acts by inverse reindexing on each part. Source:
Hillebrand et al., §2.3, corollary (2.12); the natural cardinality convention is used here. -/
private noncomputable def orbitCount {G X Y A B : Type*} [Group G] [Fintype X] [Fintype Y]
    (D : BipartiteAction G X Y) (u : A → ℕ) (v : B → ℕ) (a b : ℕ) : ℕ := by
  let := coloringAction D u v a b
  exact Nat.card (Quotient (MulAction.orbitRel G (Colorings X Y u v a b)))

private theorem transport_eq {X A : Type*} [Fintype X] {w : A → ℕ} {n : ℕ} (p : Equiv.Perm X)
    (c : {f : X → A // ∑ i, w (f i) = n}) : transport p c = c ↔ ∀ i, c.val (p i) = c.val i := by
  rw [Subtype.ext_iff, funext_iff]
  constructor
  · intro h i; simpa [transport] using (h (p i)).symm
  · intro h i; simpa [transport] using (h (p.symm i)).symm

/-- For a finite group acting separately on two finite position sets and finite palettes with
natural weights `u,v`, the number of orbits at totals `a,b`, multiplied by the group order,
is the sum over group elements of the products of the degree-`a` and degree-`b` coefficients
of their two cycle inventories. Each length-`k` cycle receives the palette inventory at the
`k`th power of its variable. Source: Hillebrand et al., §2.3, corollary (2.12) to Theorem 1;
the denominator-cleared coefficient form with finite palettes allowing zero is derived here. -/
private theorem bipartitePolya {G X Y A B : Type*} [Group G] [Fintype G] [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (D : BipartiteAction G X Y) (u : A → ℕ) (v : B → ℕ) (a b : ℕ) :
    orbitCount D u v a b * Fintype.card G = ∑ g,
      (cycleProduct (D.left g) (inventory u)).coeff a *
      (cycleProduct (D.right g) (inventory v)).coeff b := by
  classical
  let S := Colorings X Y u v a b
  let := coloringAction D u v a b
  let : Fintype S := Fintype.ofFinite S
  let : Fintype (Quotient (MulAction.orbitRel G S)) := Fintype.ofFinite _
  let (g : G) : Fintype (MulAction.fixedBy S g) := Fintype.ofFinite _
  have burn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G S
  change Nat.card (Quotient (MulAction.orbitRel G S)) * _ = _
  rw [Nat.card_eq_fintype_card, ← burn]
  apply Fintype.sum_congr
  intro g
  rw [fixedCoeff, fixedCoeff, ← Nat.card_prod, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  let eqv (c : S) : g • c = c ↔ (∀ i, c.1.val (D.left g i) = c.1.val i) ∧
      (∀ i, c.2.val (D.right g i) = c.2.val i) := by
    change (transport (D.left g) c.1, transport (D.right g) c.2) = c ↔ _
    obtain ⟨x,y⟩ := c
    simp only [Prod.mk.injEq, transport_eq]
  exact
    { toFun := fun c => (⟨c.val.1, ((eqv c.val).mp c.property).1⟩,
        ⟨c.val.2, ((eqv c.val).mp c.property).2⟩)
      invFun := fun c => ⟨(c.1.val, c.2.val), (eqv _).mpr ⟨c.1.property, c.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- For a permutation of a finite type `X`, values `v k` in a commutative monoid, and all
lengths from zero through `card X`, the cycle product equals the product of `v k` raised to
the number of length-`k` cycles. Source: Hillebrand et al., §2.3, (2.8); this regroups the
individual cycle factors used here. -/
private theorem cycleProduct_eq_counts {X R : Type*} [Fintype X] [CommMonoid R] (p : Equiv.Perm X)
    (v : ℕ → R) : cycleProduct p v =
      ∏ k ∈ range (Fintype.card X + 1), v k ^ cycleCount p k := by
  classical
  let := Fintype.ofFinite (Cycle p)
  have h (q : Cycle p) : cycleLength p q ∈ range (Fintype.card X + 1) := by
    rw [mem_range, cycleLength, Nat.card_eq_fintype_card]
    exact Nat.lt_succ_of_le (Fintype.card_subtype_le _)
  change (∏ q, v (cycleLength p q)) = _
  rw [← Finset.prod_fiberwise_of_maps_to' (fun q _ => h q) v]
  refine prod_congr rfl fun k _ => ?_
  simp [cycleCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem mapProduct {X R S : Type*} [Finite X] [CommSemiring R] [CommSemiring S]
    (p : Equiv.Perm X) (v : ℕ → R) (h : R →+* S) :
    cycleProduct p (fun k => h (v k)) = h (cycleProduct p v) := by simp [cycleProduct]

/-- For a finite group acting separately on two finite position sets, finite color palettes
of natural weights `u,v`, and totals `a,b`, the degree-`a,b` coefficient of the evaluated
bipartite cycle index equals the number of coloring orbits of that weight. The inner variable
records the first part, the outer variable the second. Source: Hillebrand et al., §2.3,
corollary (2.12); the polynomial form allowing weight zero for finite palettes is derived here. -/
private theorem orbitCount_eq_cycleIndex_coeff {G X Y A B : Type*} [Group G] [Fintype G] [Fintype X]
    [Fintype Y] [Fintype A] [Fintype B] (D : BipartiteAction G X Y) (u : A → ℕ) (v : B → ℕ)
    (a b : ℕ) : (orbitCount D u v a b : ℚ) =
      ((bipartiteCycleIndex D (fun k => C ((inventory u k).map (Nat.castRingHom ℚ)))
        (fun k => ((inventory v k).map (Nat.castRingHom ℚ)).map (C : ℚ →+* ℚ[X]))).coeff b).coeff a
      := by
  classical
  let L : ℕ[X] →+* Polynomial (Polynomial ℚ) := C.comp (mapRingHom (Nat.castRingHom ℚ))
  let R : ℕ[X] →+* Polynomial (Polynomial ℚ) := (mapRingHom C).comp (mapRingHom (Nat.castRingHom ℚ))
  change _ = ((bipartiteCycleIndex D (fun k => L (inventory u k))
    (fun k => R (inventory v k))).coeff b).coeff a
  simp only [bipartiteCycleIndex, AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff]
  have term (g : G) : ((cycleProduct (D.left g) (fun k => L (inventory u k)) *
      cycleProduct (D.right g) (fun k => R (inventory v k))).coeff b).coeff a =
      ((cycleProduct (D.left g) (inventory u)).coeff a : ℚ) *
        (cycleProduct (D.right g) (inventory v)).coeff b := by
    rw [mapProduct (D.left g) (inventory u) L, mapProduct (D.right g) (inventory v) R]
    simp [L, R, coeff_C_mul, coeff_map]
  have h := congrArg (Nat.cast : ℕ → ℚ) (bipartitePolya D u v a b)
  push_cast at h
  simp only [term, smul_eq_mul]
  rw [← h]; field_simp

private def cutEquiv {X A : Type*} [Fintype X] (w : A → ℕ) (n : ℕ) :
    {f : X → A // ∑ i, w (f i) = n} ≃
      {f : X → {c // w c ≤ n} // ∑ i, w (f i).val = n} where
  toFun f := ⟨fun i => ⟨f.val i, (single_le_sum (fun j _ => Nat.zero_le (w (f.val j)))
    (mem_univ i)).trans_eq f.property⟩, f.property⟩
  invFun f := ⟨fun i => (f.val i).val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For finite positions, a group preserving the two parts and arbitrary palettes of natural
weights, the orbit count at totals `a,b` is unchanged on restricting the two palettes to
weights at most `a,b`, respectively. Thus locally finite palettes need only finite polynomial
inventories at each bidegree. Derived here for the bivariate generating function of Hillebrand
et al., §2.3, corollary (2.12). -/
private theorem orbitCount_cutoff {G X Y A B : Type*} [Group G] [Fintype X] [Fintype Y]
    (D : BipartiteAction G X Y) (u : A → ℕ) (v : B → ℕ) (a b : ℕ) :
    orbitCount D u v a b = orbitCount D (fun c : {c // u c ≤ a} => u c.val)
      (fun c : {c // v c ≤ b} => v c.val) a b := by
  let u' (c : {c // u c ≤ a}) := u c.val
  let v' (c : {c // v c ≤ b}) := v c.val
  let := coloringAction D u v a b
  let := coloringAction D u' v' a b
  let e := (cutEquiv (X := X) u a).prodCongr (cutEquiv (X := Y) v b)
  apply Nat.card_congr
  apply Quotient.congr e
  intro x y
  change (∃ g : G, g • y = x) ↔ ∃ g : G, g • e y = e x
  exact exists_congr fun g => e.injective.eq_iff.symm


/-- For a finite group acting separately on finite position sets, arbitrary palettes of
natural weights `u,v`, and totals `a,b`, assume that the colors of weight at most the
corresponding total can be finitely enumerated on each side. The orbit count at `(a,b)`
is the `(a,b)` coefficient of the bipartite cycle index evaluated with these two truncated
inventories. Source: Hillebrand et al., §2.3, corollary (2.12); the finite-cutoff form
allowing weight zero under the stated finiteness condition is derived here. -/
private theorem bipartitePolya_of_finite_cutoffs {G X Y A B : Type*} [Group G] [Fintype G]
    [Fintype X] [Fintype Y] (D : BipartiteAction G X Y) (u : A → ℕ) (v : B → ℕ) (a b : ℕ)
    [Fintype {c // u c ≤ a}] [Fintype {c // v c ≤ b}] :
    let u' (c : {c // u c ≤ a}) := u c.val
    let v' (c : {c // v c ≤ b}) := v c.val
    (orbitCount D u v a b : ℚ) =
      ((bipartiteCycleIndex D (fun k => C ((inventory u' k).map (Nat.castRingHom ℚ)))
        (fun k => ((inventory v' k).map (Nat.castRingHom ℚ)).map (C : ℚ →+* ℚ[X]))).coeff b).coeff a
      := by
  intro u' v'
  exact (congrArg (Nat.cast : ℕ → ℚ) (orbitCount_cutoff D u v a b)).trans
    (orbitCount_eq_cycleIndex_coeff D u' v' a b)

/-- At any natural modulus `m` and offset in `ZMod m`, `r k` adds `k`, and `sr k` sends
`i` to `-1-i-(k+offset)`. Derived here from the alternating polygon of Hillebrand et al., §3. -/
def blockPerm {m : ℕ} (offset : ZMod m) : DihedralGroup m → Equiv.Perm (ZMod m)
  | .r k => Equiv.addRight k
  | .sr k => (show Function.Involutive (fun x : ZMod m => -1 - x - (k + offset)) by
      intro x; dsimp; abel).toPerm _

/-- At any natural modulus `m` and offset in `ZMod m`, the indexed block permutations form
a representation of the dihedral group. Derived here for Hillebrand et al., §3. -/
def blockRep {m : ℕ} (offset : ZMod m) : DihedralGroup m →* Equiv.Perm (ZMod m) where
  toFun := blockPerm offset
  map_one' := by ext x; change x + 0 = x; simp
  map_mul' g h := by
    cases g <;> cases h <;> ext x <;>
      simp [blockPerm, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, Equiv.Perm.mul_apply] <;> abel

/-- With `m` AT-blocks and `m` GC-blocks indexed separately by `ZMod m`, the rotation `r k`
adds `k` on both parts. The reflection `sr k` sends the AT index `i` to `-1-i-k` and the
following GC index to `-2-i-k`. This representation is defined for every natural `m`;
the finite circular-chain model uses `m > 0`. Source: Hillebrand et al., §3, (3.2)–(3.3);
the choice of origin and reflection generator is made here. -/
def blockAction (m : ℕ) : DihedralGroup m →* Equiv.Perm (ZMod m ⊕ ZMod m) where
  toFun g := Equiv.sumCongr (blockRep 0 g) (blockRep 1 g)
  map_one' := by ext (x | y) <;> simp
  map_mul' g h := by ext (x | y) <;> simp

private def blockParts (m : ℕ) : BipartiteAction (DihedralGroup m) (ZMod m) (ZMod m) :=
  ⟨blockRep 0, blockRep 1⟩

private theorem onSum_blockParts (m : ℕ) : (blockParts m).onSum = blockAction m := rfl

/-- For natural `n,k`, the inventory of positive block lengths at most `n` on a cycle of
length `k`: `X^k + X^(2k) + ⋯ + X^(nk)`. Source: Hillebrand et al., §2.5, proof of
Lemma 4, for the positive-length series. The finite truncation and substitution are made here. -/
noncomputable def blockInventory (n k : ℕ) : ℕ[X] :=
  ∑ c : Fin n, Polynomial.X ^ (k * (c.val + 1))

/-- For `m > 0` and a natural total `n`, lengths of the `m` blocks of one kind, indexed by
`ZMod m`, are encoded by labels `c i : Fin n` with `∑ i, ((c i).val + 1) = n`. Each length
is one plus the label's natural value. Source: Hillebrand et al., §2.5, block-length weighting;
the bounded vector type is defined here. -/
abbrev BlockLengths (m n : ℕ) [NeZero m] :=
  {c : ZMod m → Fin n // (∑ i, ((c i).val + 1)) = n}

/-- For positive `m` and natural totals `a,b`, count the dihedral orbits of alternating circular
chains with `m` blocks of each type, `2m` changes of type, and totals `a` AT and `b` GC pairs.
Colors of the two parts encode lengths `1,…,a` and `1,…,b`. Source: Hillebrand et al., §3;
the bounded palettes are used here because no block can exceed its total. -/
noncomputable def chainCount (m : ℕ) [NeZero m] (a b : ℕ) : ℕ :=
  Nat.card (Quot fun c d : BlockLengths m a × BlockLengths m b =>
    ∃ g : DihedralGroup m,
      d.1.val ∘ (blockRep 0 g).symm = c.1.val ∧ d.2.val ∘ (blockRep 1 g).symm = c.2.val)

private theorem chainCount_eq_orbits (m : ℕ) [NeZero m] (a b : ℕ) :
    chainCount m a b =
      orbitCount (blockParts m) (fun c : Fin a => c.val + 1) (fun c : Fin b => c.val + 1) a b := by
  unfold chainCount orbitCount
  apply Nat.card_congr
  apply Quot.congrRight
  intro c d
  change (∃ g : DihedralGroup m, _ ∧ _) ↔ ∃ g : DihedralGroup m, _ = _
  apply exists_congr
  intro g
  constructor
  · rintro ⟨hx, hy⟩
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  · intro h
    exact ⟨congrArg (fun z : BlockLengths m a × BlockLengths m b => z.1.val) h,
      congrArg (fun z : BlockLengths m a × BlockLengths m b => z.2.val) h⟩

private theorem rotationProduct {m : ℕ} [NeZero m] {R : Type*} [CommMonoid R]
    (k : ZMod m) (v : ℕ → R) : cycleProduct (Equiv.addRight k) v =
      v (addOrderOf k) ^ (m / addOrderOf k) := by
  classical
  let p := Equiv.addRight k
  let H := AddSubgroup.zmultiples k
  let Q := ZMod m ⧸ H
  have hk : (k : Q) = 0 := (QuotientAddGroup.eq_zero_iff k).mpr (AddSubgroup.mem_zmultiples k)
  have hper : Function.Periodic (cycleClass p) k := fun x => proj_step p x
  let e : Cycle p ≃ Q :=
    { toFun := Quot.lift (fun x : ZMod m => (x : Q)) (by
        rintro x _ rfl; change (x : Q) = ((x+k : ZMod m) : Q); simp [hk])
      invFun := hper.lift
      left_inv := fun q => Quot.inductionOn q fun _ => rfl
      right_inv := fun q => QuotientAddGroup.induction_on q fun _ => rfl }
  have hl (q : Cycle p) : cycleLength p q = addOrderOf k := by
    induction q using Quot.inductionOn
    rename_i y
    have h (i : ZMod m) : cycleClass p i = cycleClass p y ↔ i - y ∈ H := by
      rw [← e.injective.eq_iff]
      change (i : Q) = (y : Q) ↔ _
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    let t : {i // cycleClass p i = cycleClass p y} ≃ H :=
      { toFun := fun i => ⟨i.val - y, (h _).mp i.property⟩
        invFun := fun z => ⟨z.val + y, (h _).mpr (by simp)⟩
        left_inv := fun i => Subtype.ext (sub_add_cancel _ _)
        right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }
    exact (Nat.card_congr t).trans (Nat.card_zmultiples k)
  let := Fintype.ofFinite (Cycle p)
  change (∏ q, v (cycleLength p q)) = _
  simp only [hl, prod_const, card_univ]
  congr 1
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, ← AddSubgroup.index_eq_card,
    AddSubgroup.index_eq_card_sub, Nat.card_zmultiples, Nat.card_eq_fintype_card, ZMod.card]

private theorem involClass {X : Type*} [DecidableEq X] (p : Equiv.Perm X)
    (hp : Function.Involutive p) (x y : X) :
    cycleClass p x = cycleClass p y ↔ x ∈ ({y, p y} : Finset X) := by
  let f : Cycle p → Finset X := Quot.lift (fun i => {i, p i}) (by
    rintro i _ rfl; rw [hp i, Finset.pair_comm])
  constructor
  · intro h
    have e := congrArg f h
    change ({x, p x} : Finset X) = {y, p y} at e
    rw [← e]; simp
  · simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · rfl
    · exact proj_step p y

private theorem involLength {X : Type*} [Finite X] [DecidableEq X] (p : Equiv.Perm X)
    (hp : Function.Involutive p) (x : X) :
    cycleLength p (cycleClass p x) = if p x = x then 1 else 2 := by
  classical
  let := Fintype.ofFinite X
  let e := Equiv.subtypeEquivRight (involClass p hp · x)
  change Nat.card {i // cycleClass p i = cycleClass p x} = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  split_ifs with h <;> simp [h, Ne.symm]

private theorem reflectionProduct {X : Type*} [Fintype X] (p : Equiv.Perm X)
    (hp : Function.Involutive p) {R : Type*} [CommMonoid R] (v : ℕ → R) :
    let f := Nat.card {x // p x = x}
    cycleProduct p v = v 1 ^ f * v 2 ^ ((Fintype.card X - f) / 2) := by
  classical
  let := Fintype.ofFinite (Cycle p)
  let L := cycleLength p
  let s := univ.filter (fun q => L q = 1)
  let t := univ.filter (fun q => ¬ L q = 1)
  have ht (q : Cycle p) (hq : q ∈ t) : L q = 2 := by
    have hn := (mem_filter.mp hq).2
    induction q using Quot.inductionOn
    rename_i i
    change cycleLength p (cycleClass p i) = 2
    change cycleLength p (cycleClass p i) ≠ 1 at hn
    rw [involLength p hp i] at hn ⊢
    split_ifs at * <;> omega
  have hs (q : Cycle p) (hq : q ∈ s) : L q = 1 := (mem_filter.mp hq).2
  have hfixed : Nat.card {x // p x = x} = s.card := by
    let e : {x // p x = x} ≃ ↥s := Equiv.ofBijective
      (fun x => ⟨cycleClass p x.val, mem_filter.mpr ⟨mem_univ _, by
        simp [L, involLength, hp, x.property]⟩⟩) (by
      constructor
      · intro x y h
        have h' : cycleClass p x.val = cycleClass p y.val := congrArg Subtype.val h
        exact Subtype.ext (by simpa [y.property] using (involClass p hp _ _).mp h')
      · rintro ⟨q,hq⟩
        induction q using Quot.inductionOn
        rename_i i
        have hi := hs _ hq
        change cycleLength p (cycleClass p i) = 1 at hi
        rw [involLength p hp] at hi
        split_ifs at hi with hh
        · exact ⟨⟨i, hh⟩, rfl⟩
        · contradiction)
    simpa [Nat.card_eq_fintype_card] using Nat.card_congr e
  have total : Fintype.card X = s.card + t.card * 2 := by
    have h := groupLengths p (fun _ => (1 : ℕ))
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] at h
    rw [h, ← Finset.sum_filter_add_sum_filter_not (p := fun q => L q = 1)]
    change ∑ q ∈ s, L q + ∑ q ∈ t, L q = _
    rw [sum_congr rfl hs, sum_congr rfl ht]
    simp
  dsimp only
  rw [hfixed, show (Fintype.card X - s.card) / 2 = t.card by omega]
  change ∏ q, v (L q) = _
  rw [← Finset.prod_filter_mul_prod_filter_not (p := fun q => L q = 1)]
  change (∏ q ∈ s, v (L q)) * (∏ q ∈ t, v (L q)) = _
  rw [prod_congr rfl (fun q h => congrArg v (hs q h)),
    prod_congr rfl (fun q h => congrArg v (ht q h))]
  simp

private theorem fixedOdd {m : ℕ} [NeZero m] (hm : Odd m) (a : ZMod m) :
    Nat.card {x : ZMod m // -1 - x - a = x} = 1 := by
  let e := Equiv.subtypeEquivRight (fun x : ZMod m => eq_comm (a := -1-x-a) (b := x))
  rw [Nat.card_congr e]
  change ({x : ZMod m | x = -1 - x - a} : Set (ZMod m)).ncard = 1
  rw [MetaMathlibExt.reflection_shift_solutions_odd m a hm, Set.ncard_singleton]

private theorem fixedEven {m : ℕ} [NeZero m] (hm : Even m) (a : ZMod m) :
    Nat.card {x : ZMod m // -1 - x - a = x} = if Even a.val then 0 else 2 := by
  let e := Equiv.subtypeEquivRight (fun x : ZMod m => eq_comm (a := -1-x-a) (b := x))
  rw [Nat.card_congr e]
  change ({x : ZMod m | x = -1 - x - a} : Set (ZMod m)).ncard = _
  split_ifs with ha
  · rw [MetaMathlibExt.reflection_shift_solutions_even_even m a hm ha, Set.ncard_empty]
  · have ho := Nat.not_even_iff_odd.mp ha
    rw [MetaMathlibExt.reflection_shift_solutions_even_odd m a hm ho, Set.ncard_pair]
    obtain ⟨k,hk⟩ := hm
    obtain ⟨j,hj⟩ := ho
    have h₁ : ((-1 : ℤ) - a.val) / 2 = -(j + 1) := by rw [hj]; push_cast; omega
    have h₂ : ((m : ℤ) - 1 - a.val) / 2 = k - (j + 1) := by rw [hj, hk]; push_cast; omega
    rw [h₁, h₂]
    push_cast
    intro he
    have hz : (k : ZMod m) = 0 := by linear_combination -he
    have hd := (ZMod.natCast_eq_zero_iff k m).mp hz
    have hm' := NeZero.pos m
    have hk' : 0 < k := by omega
    have := Nat.le_of_dvd hk' hd
    omega

private theorem evenSucc {m : ℕ} [NeZero m] (hm : Even m) (i : ZMod m) :
    Even (i + 1).val ↔ ¬ Even i.val := by
  let h := ZMod.castHom (even_iff_two_dvd.mp hm) (ZMod 2)
  have hc (x : ZMod m) : Even x.val ↔ h x = 0 := by
    change Even x.val ↔ ZMod.cast x = (0 : ZMod 2)
    rw [← ZMod.natCast_val, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  rw [hc, hc, map_add, map_one]
  exact (by decide : ∀ t : ZMod 2, t + 1 = 0 ↔ ¬ t = 0) _

private theorem evenSum {m : ℕ} [NeZero m] (hm : Even m) (A B : ℕ) :
    (∑ i : ZMod m, if Even i.val then A else B) = (m / 2) * A + (m / 2) * B := by
  classical
  let p (i : ZMod m) := Even i.val
  let e : {i // ¬p i} ≃ Subtype p := (Equiv.addRight (1 : ZMod m)).subtypeEquiv
    (fun i => (evenSucc hm i).symm)
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_subtype] at hcard
  have ht := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod m))) p
  rw [card_univ, ZMod.card] at ht
  rw [hcard] at ht
  have hc : (univ.filter p).card = m / 2 := calc
    _ = ((univ.filter p).card + (univ.filter p).card) / 2 := by omega
    _ = m / 2 := congrArg (· / 2) ht
  have hc' : (univ.filter fun i => ¬p i).card = m / 2 := hcard.trans hc
  change (∑ i, if p i then A else B) = _
  simp only [sum_ite, sum_const, hc, hc', nsmul_eq_mul, Nat.cast_id]

/-- For natural `m,a,b`, the rotation numerator sums over divisors `d` of `m` with multiplicity
`φ(d)` the product of the two required coefficients of `f(t^d)^(m/d)`, using the corresponding
truncation of the positive-length inventory. Source: Hillebrand et al., §3, (3.2)–(3.3). -/
noncomputable def rotationNumerator (m a b : ℕ) : ℕ :=
  ∑ d ∈ m.divisors, d.totient * (blockInventory a d ^ (m/d)).coeff a *
    (blockInventory b d ^ (m/d)).coeff b

/-- For natural `m,n,s`, the degree-`n` coefficient of the positive-length inventory for
`s` singleton cycles and `(m-s)/2` paired cycles, with natural subtraction and division.
Source: Hillebrand et al., §3, reflection terms in (3.2)–(3.3). -/
noncomputable def axisCoeff (m n s : ℕ) : ℕ :=
  (blockInventory n 1 ^ s * blockInventory n 2 ^ ((m-s)/2)).coeff n

private theorem dihedralSum {m : ℕ} [NeZero m] (F : DihedralGroup m → ℕ) :
    ∑ g, F g = ∑ i, F (.r i) + ∑ i, F (.sr i) := by
  rw [← DihedralGroup.equivSum.symm.sum_comp F, Fintype.sum_sum_type]
  rfl

private theorem reflectionTerm {m : ℕ} [NeZero m] (a b : ℕ) (i : ZMod m) :
    (cycleProduct ((blockParts m).left (.sr i)) (blockInventory a)).coeff a *
        (cycleProduct ((blockParts m).right (.sr i)) (blockInventory b)).coeff b =
      if Odd m then axisCoeff m a 1 * axisCoeff m b 1 else if Even i.val then
        axisCoeff m a 0 * axisCoeff m b 2 else axisCoeff m a 2 * axisCoeff m b 0 := by
  have h (o : ZMod m) (n : ℕ) : (cycleProduct (blockPerm o (.sr i)) (blockInventory n)).coeff n =
      axisCoeff m n (Nat.card {x : ZMod m // -1-x-(i+o) = x}) := by
    rw [reflectionProduct _ (by intro x; change -1-(-1-x-(i+o))-(i+o) = x; abel)]
    simp [axisCoeff, ZMod.card, blockPerm]
  change (cycleProduct (blockPerm 0 (.sr i)) (blockInventory a)).coeff a *
    (cycleProduct (blockPerm 1 (.sr i)) (blockInventory b)).coeff b = _
  rw [h, h, add_zero]
  by_cases hm : Odd m
  · rw [fixedOdd hm i, fixedOdd hm (i+1), ite_eq_left hm]
  · have hev := Nat.not_odd_iff_even.mp hm
    rw [fixedEven hev i, fixedEven hev (i+1), ite_eq_right hm]
    by_cases hi : Even i.val <;> simp [evenSucc hev, hi]

private theorem chainSum (m : ℕ) [NeZero m] (a b : ℕ) :
    chainCount m a b * (2*m) = rotationNumerator m a b +
      if Odd m then m * (axisCoeff m a 1 * axisCoeff m b 1)
      else (m/2) * (axisCoeff m a 0 * axisCoeff m b 2) +
        (m/2) * (axisCoeff m a 2 * axisCoeff m b 0) := by
  let D := blockParts m
  let F (g : DihedralGroup m) := (cycleProduct (D.left g) (blockInventory a)).coeff a *
      (cycleProduct (D.right g) (blockInventory b)).coeff b
  have h := bipartitePolya D (fun c : Fin a => c.val + 1) (fun c : Fin b => c.val + 1) a b
  change orbitCount (blockParts m) _ _ a b * _ = ∑ g, F g at h
  rw [← chainCount_eq_orbits] at h
  rw [DihedralGroup.card, dihedralSum F] at h
  rw [h]
  congr 1
  · change (∑ i : ZMod m, (cycleProduct (Equiv.addRight i) (blockInventory a)).coeff a *
      (cycleProduct (Equiv.addRight i) (blockInventory b)).coeff b) = _
    simp_rw [rotationProduct]
    rw [MetaMathlibExt.sum_zmod_addOrderOf m (fun d =>
      (blockInventory a d ^ (m/d)).coeff a * (blockInventory b d ^ (m/d)).coeff b)]
    simp [rotationNumerator, mul_assoc]
  · change (∑ i : ZMod m, (cycleProduct ((blockParts m).left (.sr i)) (blockInventory a)).coeff a *
      (cycleProduct ((blockParts m).right (.sr i)) (blockInventory b)).coeff b) = _
    simp_rw [reflectionTerm]
    split_ifs with ho
    · simp [ZMod.card]
    · exact evenSum (Nat.not_odd_iff_even.mp ho) _ _

/-- For `m > 0` and natural totals `a,b`, the orbit count for `2m` alternations is the
rotation divisor sum divided by `2m`, plus the odd reflection coefficient product divided by
two, or, for even `m`, the two vertex/edge reflection coefficient products divided by four.
The odd axes fix one block of each type; the even terms use two fixed blocks of just one
type. Source: Hillebrand et al., §3, (3.2)–(3.3), at bidegree `(a,b)`. -/
theorem circularDNA (m : ℕ) [NeZero m] (a b : ℕ) :
    (chainCount m a b : ℚ) = (rotationNumerator m a b : ℚ) / (2*m) +
      if Odd m then (axisCoeff m a 1 : ℚ) * axisCoeff m b 1 / 2
      else (axisCoeff m a 2 : ℚ) * axisCoeff m b 0 / 4 +
        (axisCoeff m a 0 : ℚ) * axisCoeff m b 2 / 4 := by
  have h := chainSum m a b
  have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  by_cases ho : Odd m
  · rw [ite_eq_left ho] at h ⊢
    have hc := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast at hc
    field_simp
    linear_combination hc
  · rw [ite_eq_right ho] at h ⊢
    have hd : m / 2 * 2 = m := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho))
    have hd' := congrArg (Nat.cast : ℕ → ℚ) hd
    have hc := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hc hd'
    have half : ((m / 2 : ℕ) : ℚ) = m / 2 := by linarith only [hd']
    rw [half] at hc
    field_simp
    linarith only [hc]

/-- For natural `k,l,r` the positive-composition coefficient is one when `l=r=0`, is
`choose (r/k-1) (l-1)` when `l>0`, `k∣r` and `k*l≤r`, and is zero otherwise. Source:
Hillebrand et al., §2.5, Lemma 5, (2.17) for `k,l>0`; the zero-power branch depends on
`r`, not `k`, and is derived here. Its inventory interpretation below requires `k>0`. -/
def lengthWays (k l r : ℕ) : ℕ :=
  if l = 0 then if r = 0 then 1 else 0
  else if k ∣ r ∧ k*l ≤ r then (r/k-1).choose (l-1) else 0

private theorem tupleInventory (n k l : ℕ) :
    blockInventory n k ^ l = ∑ f : Fin l → Fin n,
      (Polynomial.X : ℕ[X]) ^ (k * ((∑ i, (f i).val) + l)) := by
  classical
  calc
    _ = ∏ _ : Fin l, (∑ c : Fin n, (Polynomial.X : ℕ[X]) ^ (k * (c.val+1))) := by
      simp [blockInventory]
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Fintype.sum_congr
      intro f
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [← Finset.mul_sum]
      simp [Finset.sum_add_distrib]

/-- For a positive cycle length `k`, any natural number `l` of cycles, and degree `r` at most
the palette cutoff `n`, the coefficient of degree `r` in `f(t^k)^l` is `lengthWays k l r`.
The cutoff inventory is `f(t)=t+⋯+t^n`. Source: Hillebrand et al., §2.5, Lemma 5, (2.17)
for `l>0`; the corrected branch `l=0` is derived from the coefficient of the constant one. -/
theorem coeff_blockInventory_pow (n k l r : ℕ) (hk : 0 < k) (hr : r ≤ n) :
    (blockInventory n k ^ l).coeff r = lengthWays k l r := by
  classical
  by_cases hl : l = 0
  · subst l; simp [lengthWays, Polynomial.coeff_one]
  rw [tupleInventory, coeff_sum_monomials]
  let T := {f : Fin l → Fin n // k * ((∑ i, (f i).val) + l) = r}
  change Nat.card T = _
  by_cases good : k ∣ r ∧ k*l ≤ r
  · let s := r/k - l
    have hkr := Nat.mul_div_cancel' good.1
    have hle : l ≤ r/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using good.2)
    have hsl : s+l = r/k := Nat.sub_add_cancel hle
    have hsr : s < r := by have := Nat.div_le_self r k; omega
    let V := Finset.Nat.antidiagonalTuple l s
    have sumT (f : T) : (∑ i, (f.val i).val) = s := by
      have hmul : k * ((∑ i, (f.val i).val) + l) = k * (s+l) := by rw [f.property, hsl, hkr]
      have := Nat.eq_of_mul_eq_mul_left hk hmul
      omega
    have sumV (v : ↥V) : ∑ i, v.val i = s := Finset.Nat.mem_antidiagonalTuple.mp v.property
    let e : T ≃ ↥V :=
      { toFun := fun f => ⟨fun i => (f.val i).val, Finset.Nat.mem_antidiagonalTuple.mpr (sumT f)⟩
        invFun := fun v => ⟨fun i => ⟨v.val i, by
          have hi := Finset.single_le_sum (f := v.val) (fun j _ => Nat.zero_le (v.val j))
            (Finset.mem_univ i)
          rw [sumV] at hi
          omega⟩, by change k * ((∑ i, v.val i)+l) = r; rw [sumV, hsl, hkr]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    change (Finset.Nat.antidiagonalTuple l s).card = _
    rw [← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple, ← Finset.map_sym_eq_piAntidiag,
      Finset.card_map, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
    simp only [lengthWays, hl, good, ite_false]
    rw [show l+s-1 = r/k-1 by omega, ← Nat.choose_symm (show s ≤ r/k-1 by omega)]
    congr 1; omega
  · have : IsEmpty T := ⟨fun f => good ⟨⟨_, f.property.symm⟩, by
      rw [← f.property]; exact Nat.mul_le_mul_left k (Nat.le_add_left _ _)⟩⟩
    simp [lengthWays, hl, good]

/-- For natural `m,n,s`, the coefficient on a reflection axis is the convolution over
`r=0,…,n` of the length counts for `s` singleton cycles and `(m-s)/2` paired cycles with
totals `r,n-r`. Derived here by multiplying the two inventories in Hillebrand et al., §3,
using §2.5, Lemma 5 with the corrected zero-power coefficient. -/
theorem axisCoeff_eq_sum (m n s : ℕ) : axisCoeff m n s = ∑ r ∈ range (n+1),
    lengthWays 1 s r * lengthWays 2 ((m-s)/2) (n-r) := by
  rw [axisCoeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (blockInventory n 1 ^ s).coeff i * (blockInventory n 2 ^ ((m-s)/2)).coeff j)]
  refine sum_congr rfl fun r hr => ?_
  rw [coeff_blockInventory_pow _ _ _ _ one_pos (by have := mem_range.mp hr; omega),
    coeff_blockInventory_pow _ _ _ _ (by decide) (Nat.sub_le _ _)]

/-- For positive `m` and natural AT and GC totals, the rotation contribution's numerator is
the divisor sum of Euler's totient times the two closed positive-composition counts.
Derived here from Hillebrand et al., §3, (3.2)–(3.3) and §2.5, Lemma 5. -/
theorem rotationNumerator_eq_sum (m : ℕ) [NeZero m] (a b : ℕ) : rotationNumerator m a b =
    ∑ d ∈ m.divisors, d.totient * lengthWays d (m/d) a * lengthWays d (m/d) b := by
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  rw [coeff_blockInventory_pow _ _ _ _ hp le_rfl, coeff_blockInventory_pow _ _ _ _ hp le_rfl]


/-- For natural `m,a,b`, evaluate the length-composition formula using only natural-number
arithmetic. Each divisor contributes the product of the two `lengthWays` weighted by its
totient. Each reflection contributes the product of two singleton/pair convolutions; the
sum is divided by `2m` (natural division, hence zero if `m=0`). Derived here from Hillebrand
et al., §2.5 and §3, (3.2)–(3.3), with the corrected zero-power coefficient. -/
def countByLengths (m a b : ℕ) : ℕ :=
  let rotations := ∑ d ∈ m.divisors, d.totient * lengthWays d (m / d) a * lengthWays d (m / d) b
  let axis (n s : ℕ) := ∑ r ∈ range (n + 1),
    lengthWays 1 s r * lengthWays 2 ((m - s) / 2) (n - r)
  (rotations + if Odd m then m * (axis a 1 * axis b 1) else
    (m / 2) * (axis a 0 * axis b 2) + (m / 2) * (axis a 2 * axis b 0)) / (2 * m)

/-- For positive `m` and natural AT and GC totals `a,b`, the number of dihedral orbits of
positive block lengths equals the natural-number formula `countByLengths m a b`. Derived here
from the coefficient formula of Hillebrand et al., §2.5 and §3, including the corrected
constant-power case. -/
theorem chainCount_eq_countByLengths (m : ℕ) [NeZero m] (a b : ℕ) :
    chainCount m a b = countByLengths m a b := by
  have h := congrArg (· / (2 * m)) (chainSum m a b)
  simpa only [Nat.mul_div_cancel _ (Nat.mul_pos two_pos (NeZero.pos m)), countByLengths,
    axisCoeff_eq_sum, rotationNumerator_eq_sum] using h

/-- The formal series for positive block lengths has rational coefficient zero in degree zero
and one in every positive degree, and multiplication by `1-X` gives `X` (the formal meaning
of `X/(1-X)`). Source: Hillebrand et al., §2.5, proof of Lemma 4, which derives
`f(X) = X(1-X)⁻¹` from the positive-length series; the identity here clears the denominator. -/
theorem blockLength_geometric :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else 1) * (1 - PowerSeries.X) =
      PowerSeries.X := by
  rw [mul_sub, mul_one]
  ext n
  cases n with
  | zero => simp
  | succ n => cases n <;> simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_X]

/-- At every degree `r ≤ n`, the length inventory truncated at `n` has the same coefficient
as the formal series with one color in each positive degree and none in degree zero.
The unbounded series is from Hillebrand et al., §2.5, proof of Lemma 4; agreement through
the cutoff is derived here by the single-block coefficient formula. -/
theorem blockInventory_truncation (n r : ℕ) (hr : r ≤ n) :
    ((blockInventory n 1).coeff r : ℚ) =
      PowerSeries.coeff r (PowerSeries.mk (fun j => if j = 0 then (0 : ℚ) else 1)) := by
  have h := coeff_blockInventory_pow n 1 1 r one_pos hr
  rw [pow_one] at h
  rw [h, PowerSeries.coeff_mk]
  cases r <;> simp [lengthWays]

private theorem chainCount_one_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : 0 < chainCount 1 a b := by
  classical
  rw [chainCount_eq_orbits]
  let u (x : Fin a) := x.val + 1
  let v (x : Fin b) := x.val + 1
  let S := Colorings (ZMod 1) (ZMod 1) u v a b
  let := coloringAction (blockParts 1) u v a b
  let c : S := (⟨fun _ => ⟨a-1, by omega⟩, by simp [u, Nat.sub_add_cancel ha]⟩,
      ⟨fun _ => ⟨b-1, by omega⟩, by simp [v, Nat.sub_add_cancel hb]⟩)
  let : Nonempty (Quotient (MulAction.orbitRel (DihedralGroup 1) S)) := ⟨Quotient.mk _ c⟩
  exact Nat.card_pos (α := Quotient (MulAction.orbitRel (DihedralGroup 1) S))

/-- For positive AT and GC totals `a,b`, normalizing the number of distinct chains for each
block-pair count `1,…,min a b` by their sum gives probabilities summing to one. Index `i`
represents `2(i+1)` alternations. Source: Hillebrand et al., §3 (normalization over the
alternation number); nonvanishing of the denominator is derived here. -/
theorem alternation_normalization (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let w (i : Fin (min a b)) : ℚ := chainCount (i.val+1) a b
    ∑ i, w i / (∑ j, w j) = 1 := by
  intro w
  have hp : 0 < ∑ i, w i := by
    apply Finset.sum_pos'
    · intro i _; dsimp [w]; positivity
    · let i : Fin (min a b) := ⟨0, lt_min ha hb⟩
      refine ⟨i, mem_univ _, ?_⟩
      change 0 < (chainCount 1 a b : ℚ)
      exact_mod_cast chainCount_one_pos a b ha hb
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hp.ne']

end Domains.Biology.ComputationalBiology.BipartitePolyaDNA
