/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.Deck
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Data.Finite.Perm
import Mathlib.Topology.Homeomorph.Lemmas
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Tactic

/-! # Deck transformations of a disconnected covering

A deck transformation can exchange two connected components precisely when their maps are
isomorphic over the fixed base. Choose a representative of each such type and an identification
with each of its copies. The full group is the product over the types of their permutational
wreath groups: independently permute the copies and choose a deck transformation in each copy.
The function group is unrestricted, including for infinite multiplicities. We use the action
at the *destination* copy so that multiplication has the usual semidirect-product order.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, printed p. 57, describes disconnected circle covers as disjoint unions;
  Proposition 1.39(b), printed p. 71, treats the deck group of a path-connected cover. The
  decomposition for arbitrary multiplicities of component types is derived here.
-/

noncomputable section

open Set Function Topology

namespace ComponentDeck

variable {T X : Type*} (I : T → Type*) {A : T → Type*} [∀ t, TopologicalSpace (A t)]

/- The topological sum has one summand for each pair (type, copy). -/
public abbrev CopiesSpace (A : T → Type*) := Σ c : Sigma I, A c.1
public abbrev copiesMap (q : ∀ t, A t → X) (z : CopiesSpace I A) := q z.1.1 z.2
public abbrev incl {t : T} (i : I t) (a : A t) : CopiesSpace I A := ⟨⟨t, i⟩, a⟩

/- Mathlib's arrow equivalence reindexes deck coordinates by inverse permutation. -/
public def reindex (J : Type*) {Y : Type*} [TopologicalSpace Y] (q : Y → X) :
    Equiv.Perm J →* MulAut (J → deck q) where
  toFun σ := MulEquiv.arrowCongr σ (MulEquiv.refl (deck q))
  map_one' := rfl
  map_mul' _ _ := rfl

public theorem reindex_apply (J : Type*) {Y : Type*} [TopologicalSpace Y] (q : Y → X)
    (s : Equiv.Perm J) (v : J → deck q) (j : J) : reindex J q s v j = v (s.symm j) := by rfl

/-- **The permutation group of copies acting on component deck coordinates.**

Given a map $q:A\to X$ and a set $J$ of labeled copies, take the semidirect product
$D^J\rtimes\operatorname{Sym}(J)$, where $D$ is the deck group of $q$. A permutation $s$ sends
the coordinate function $v$ to $j\mapsto v(s^{-1}j)$. All functions are allowed, not only those
with finite support.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, p. 57, for disconnected circle covers, and Proposition 1.39(b),
p. 71, for deck groups of connected covers. The component factor with this reindexing convention
is used here. -/
public abbrev Factor (J : Type*) {Y : Type*} [TopologicalSpace Y] (q : Y → X) :=
  (J → deck q) ⋊[reindex J q] Equiv.Perm J

private def push (q : ∀ t, A t → X) : (∀ t, Factor (I t) (q t)) →* deck (copiesMap I q) where
  toFun k := ⟨{
    toFun := fun ⟨⟨t, j⟩, x⟩ ↦ incl I ((k t).right j) ((k t).left ((k t).right j) • x)
    invFun := fun ⟨⟨t, j⟩, x⟩ ↦ incl I ((k t).right.symm j) (((k t).left j)⁻¹ • x)
    left_inv := by rintro ⟨⟨t, j⟩, x⟩; simp [incl, inv_smul_smul]
    right_inv := by rintro ⟨⟨t, j⟩, x⟩; simp [incl, smul_inv_smul]
    continuous_toFun := by
      apply continuous_sigma; rintro ⟨t, j⟩
      exact continuous_sigmaMk.comp (((k t).left ((k t).right j)).val.continuous)
    continuous_invFun := by
      apply continuous_sigma; rintro ⟨t, j⟩
      exact continuous_sigmaMk.comp (((k t).left j).val.symm.continuous) },
    funext fun ⟨⟨t, j⟩, x⟩ ↦ deck.proj_smul _ _⟩
  map_one' := by apply Subtype.ext; apply Homeomorph.ext; rintro ⟨⟨t, j⟩, x⟩; rfl
  map_mul' k l := by
    apply Subtype.ext; apply Homeomorph.ext; rintro ⟨⟨t, j⟩, x⟩
    let σ := (k t).right; let τ := (l t).right
    change incl I (σ (τ j)) (((k t).left (σ (τ j)) * (l t).left (σ.symm (σ (τ j)))) • x) = _
    rw [Equiv.symm_apply_apply, mul_smul]; rfl

private lemma push_inj [∀ t, Nonempty (A t)] (q : ∀ t, A t → X) : Injective (push I q) := by
  intro k l eq; funext t
  have acteq (j : I t) (a : A t) :=
    congrArg (fun h : deck (copiesMap I q) ↦ h.val (incl I j a)) eq
  have σ : (k t).right = (l t).right := by
    ext j; have e := congrArg Sigma.fst (acteq j (Classical.arbitrary _))
    exact eq_of_heq (Sigma.mk.inj e).2
  apply SemidirectProduct.ext _ σ; funext j; apply Subtype.ext; apply Homeomorph.ext; intro a
  obtain ⟨i, rfl⟩ := (k t).right.surjective j; have h := acteq i a
  change incl I ((k t).right i) ((k t).left ((k t).right i) • a) =
    incl I ((l t).right i) ((l t).left ((l t).right i) • a) at h
  rw [← σ] at h; exact eq_of_heq (Sigma.mk.inj h).2

section Moves

variable {C : Type*} {V : C → Type*} [∀ c, TopologicalSpace (V c)] [∀ c, ConnectedSpace (V c)]

private def dest (g : Sigma V ≃ₜ Sigma V) (c : C) : C := (g ⟨c, Classical.arbitrary _⟩).1
private lemma dest_apply (g : Sigma V ≃ₜ Sigma V) {c : C} (a : V c) : (g ⟨c, a⟩).1 = dest g c := by
  let : TopologicalSpace C := ⊥; have : DiscreteTopology C := ⟨rfl⟩
  have hf : Continuous (Sigma.fst : Sigma V → C) := continuous_sigma fun _ ↦ continuous_const
  exact TotallyDisconnectedSpace.eq_of_continuous _ ((hf.comp g.continuous).comp continuous_sigmaMk)
    a (Classical.arbitrary _)

private lemma dest_cancel (g : Sigma V ≃ₜ Sigma V) (c : C) : dest g.symm (dest g c) = c := by
  let a := Classical.arbitrary (V c); let z := g ⟨c, a⟩
  have h := dest_apply g.symm z.2; change (g.symm z).1 = dest g.symm z.1 at h
  rw [show z.1 = dest g c from dest_apply ..] at h
  exact h.symm.trans (congrArg Sigma.fst (g.symm_apply_apply _))
private def destPerm (g : Sigma V ≃ₜ Sigma V) : Equiv.Perm C where
  toFun := dest g
  invFun := dest g.symm
  left_inv := dest_cancel g
  right_inv := dest_cancel g.symm

private def chart (c : C) : V c ≃ₜ {z : Sigma V // z.1 = c} where
  toFun a := ⟨⟨c, a⟩, rfl⟩
  invFun z := z.property ▸ z.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨_, a⟩, rfl⟩; rfl
  continuous_toFun := continuous_sigmaMk.subtype_mk _
  continuous_invFun := by
    apply (IsEmbedding.sigmaMk (i := c)).continuous_iff.mpr
    convert continuous_subtype_val using 1; funext z; rcases z with ⟨⟨_, a⟩, rfl⟩; rfl

private lemma dest_iff (g : Sigma V ≃ₜ Sigma V) (c : C) (z : Sigma V) :
    z.1 = c ↔ (g z).1 = dest g c := by
  rw [dest_apply g z.2]; exact (destPerm g).injective.eq_iff.symm
private def trip (g : Sigma V ≃ₜ Sigma V) (c : C) : V c ≃ₜ V (dest g c) :=
  ((chart c).trans (g.subtype (dest_iff g c))).trans (chart _).symm
private lemma trip_spec (g : Sigma V ≃ₜ Sigma V) (c : C) (a : V c) :
    Sigma.mk (dest g c) (trip g c a) = g ⟨c, a⟩ := by
  have h := (chart (dest g c)).apply_symm_apply ((g.subtype (dest_iff g c)) (chart c a))
  exact congrArg Subtype.val h

end Moves

private lemma push_surj [∀ t, ConnectedSpace (A t)] (q : ∀ t, A t → X)
    (sep : ∀ {s t} (h : A s ≃ₜ A t), q t ∘ h = q s → s = t) : Surjective (push I q) := by
  intro g
  have coverEq (c : Sigma I) (a : A c.1) : q (dest g.val c).1 (trip g.val c a) = q c.1 a :=
    (congrArg (copiesMap I q) (trip_spec g.val c a)).trans (congrFun g.property _)
  have typ (c : Sigma I) : (dest g.val c).1 = c.1 := (sep (trip g.val c) (funext (coverEq c))).symm
  have piece (t : T) (j : I t) : ∃ k : I t, ∃ d : deck (q t),
      ∀ a : A t, g.val (incl I j a) = incl I k (d • a) := by
    let c := dest g.val ⟨t, j⟩
    have packed : ∃ h : A t ≃ₜ A c.1, ∀ a : A t, g.val (incl I j a) = Sigma.mk c (h a) :=
      ⟨trip g.val ⟨t, j⟩, fun a ↦ (trip_spec g.val ⟨t, j⟩ a).symm⟩
    have ht : c.1 = t := typ ⟨t, j⟩
    generalize c = u at packed ht; rcases u with ⟨s, k⟩; change s = t at ht; subst s
    obtain ⟨h, key⟩ := packed; refine ⟨k, ⟨h, funext fun a ↦ ?_⟩, key⟩
    exact (congrArg (copiesMap I q) (key a)).symm.trans (congrFun g.property _)
  choose ix d hd using piece
  have hi (t : T) (j : I t) : (⟨t, ix t j⟩ : Sigma I) = dest g.val ⟨t, j⟩ :=
    (congrArg Sigma.fst (hd t j (Classical.arbitrary _))).symm.trans (dest_apply ..)
  have hb (t : T) : Bijective (ix t) := by
    constructor
    · intro i j e; have he := (hi t i).symm.trans ((congrArg (Sigma.mk t) e).trans (hi t j))
      exact eq_of_heq (Sigma.mk.inj ((destPerm g.val).injective he)).2
    · intro j; obtain ⟨⟨s, i⟩, h⟩ := (destPerm g.val).surjective ⟨t, j⟩
      change dest g.val ⟨s, i⟩ = ⟨t, j⟩ at h; have eq := (hi s i).trans h
      obtain rfl := (Sigma.mk.inj eq).1; exact ⟨i, eq_of_heq (Sigma.mk.inj eq).2⟩
  let σ (t : T) := Equiv.ofBijective (ix t) (hb t)
  let k (t : T) : Factor (I t) (q t) := ⟨fun j ↦ d t ((σ t).symm j), σ t⟩
  refine ⟨k, Subtype.ext (Homeomorph.ext ?_)⟩; rintro ⟨⟨t, j⟩, a⟩
  change incl I ((σ t) j) ((d t ((σ t).symm ((σ t) j))) • a) = _
  rw [Equiv.symm_apply_apply]; exact (hd t j a).symm

/-- **Deck transformations of a topological sum of repeated connected maps.**

For each type $t$ take a map $q_t:A_t\to X$ with nonempty connected source and a set $I_t$ of
copies. Assume distinct types are not isomorphic over $X$. On the topological disjoint union use
$q_t$ on each copy. Its group of self-homeomorphisms over $X$ is isomorphic to the product over
$t$ of $D_t^{I_t}\rtimes\operatorname{Sym}(I_t)$, with $D_t$ the self-homeomorphisms of $A_t$
over $X$. This description of the group does not require the sum map to be a covering.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, p. 57, for disconnected circle covers, and Proposition 1.39(b),
p. 71, for deck groups of connected covers. The repeated-summand decomposition is derived here,
not stated for arbitrary component types by the cited results. -/
public def ofCopies [∀ t, ConnectedSpace (A t)] (q : ∀ t, A t → X)
    (sep : ∀ {s t} (h : A s ≃ₜ A t), q t ∘ h = q s → s = t) :
    (∀ t, Factor (I t) (q t)) ≃* deck (copiesMap I q) :=
  MulEquiv.ofBijective (push I q) ⟨push_inj I q, push_surj I q sep⟩

public theorem ofCopies_apply [∀ t, ConnectedSpace (A t)] (q : ∀ t, A t → X)
    (sep : ∀ {s t} (h : A s ≃ₜ A t), q t ∘ h = q s → s = t) (k : ∀ t, Factor (I t) (q t))
    {t : T} (j : I t) (a : A t) :
    (ofCopies I q sep k).val (incl I j a) =
      incl I ((k t).right j) ((k t).left ((k t).right j) • a) := by rfl

/-- **Counting deck transformations when component types and multiplicities are finite.**

Suppose a topological sum contains $m_t$ copies of each of finitely many pairwise nonisomorphic
maps $q_t$ over the fixed base, each with nonempty connected source. If each component deck
group has finite order $d_t$, the full deck group has order $\prod_t d_t^{m_t}m_t!$. With
natural cardinality taken as zero on infinite groups, the numerical identity also holds without
finiteness of the component groups.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, p. 57, for disconnected circle covers, and Proposition 1.39(b),
p. 71, for deck groups of connected covers. The count for repeated connected maps is derived
here from their actual deck group, rather than from a count of fiber permutations alone. -/
public theorem copies_card [∀ t, ConnectedSpace (A t)] [Fintype T] [∀ t, Finite (I t)]
    (q : ∀ t, A t → X) (sep : ∀ {s t} (h : A s ≃ₜ A t), q t ∘ h = q s → s = t) :
    Nat.card (deck (copiesMap I q)) =
      ∏ t, (Nat.card (deck (q t))) ^ (Nat.card (I t)) * (Nat.card (I t)).factorial := by
  rw [Nat.card_congr (ofCopies I q sep).symm.toEquiv, Nat.card_pi]
  apply Finset.prod_congr rfl; intro t _; rw [SemidirectProduct.card, Nat.card_fun, Nat.card_perm]

section Components

variable {E : Type*} [TopologicalSpace E] (p : E → X)

/- Use the actual component as a subspace of the original total space. -/
public abbrev piece (c : ConnectedComponents E) : Set E := ConnectedComponents.mk ⁻¹' {c}
public abbrev part (c : ConnectedComponents E) : piece c → X := fun y ↦ p y.val

private instance (c : ConnectedComponents E) : ConnectedSpace (piece c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  apply isConnected_iff_connectedSpace.mp
  change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]; exact isConnected_connectedComponent

/-- **When components of a map have the same type over the base.**

Two connected components of the domain of $p:E\to X$, with their subspace topologies, have the
same type if there is a homeomorphism between them taking each point to a point with the same
image under $p$. Neither equal sheet number nor an abstract homeomorphism of the domains is the
definition.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, p. 57, for disconnected circle covers, and Proposition 1.39(b),
p. 71, for deck groups of connected covers. The component relation over a fixed base is used
here. -/
public def sameType : Setoid (ConnectedComponents E) where
  r c d := ∃ h : piece c ≃ₜ piece d, part p d ∘ h = part p c
  iseqv := by
    constructor
    · intro c; exact ⟨.refl _, rfl⟩
    · rintro c d ⟨h, he⟩; refine ⟨h.symm, funext fun x ↦ ?_⟩
      exact (congrFun he (h.symm x)).symm.trans (congrArg (part p d) (h.apply_symm_apply x))
    · rintro c d e ⟨h, he⟩ ⟨k, hk⟩
      exact ⟨h.trans k, funext fun x ↦ (congrFun hk (h x)).trans (congrFun he x)⟩

public abbrev Kind := Quotient (sameType p)
public abbrev copies (t : Kind p) := {c : ConnectedComponents E // Quotient.mk (sameType p) c = t}
public abbrev sample (t : Kind p) := ↥(piece t.out)
public abbrev baseMap (t : Kind p) : sample p t → X := part p t.out

private lemma sepType {s t : Kind p} (h : sample p s ≃ₜ sample p t)
    (he : baseMap p t ∘ h = baseMap p s) : s = t := by
  have eq : Quotient.mk (sameType p) s.out = Quotient.mk _ t.out :=
    Quotient.sound (show (sameType p).r s.out t.out from ⟨h, he⟩)
  simpa only [Quotient.out_eq] using eq

private lemma exists_copy {t : Kind p} (i : copies p t) :
    ∃ h : sample p t ≃ₜ piece i.val, part p i.val ∘ h = baseMap p t :=
  Quotient.exact ((Quotient.out_eq t).trans i.property.symm)
private def copyHomeo {t : Kind p} (i : copies p t) : sample p t ≃ₜ piece i.val :=
  (exists_copy p i).choose

public def copyPoint {t : Kind p} (i : copies p t) (x : sample p t) : E := (copyHomeo p i x).val
public theorem copyPoint_over {t : Kind p} (i : copies p t) (x : sample p t) :
    p (copyPoint p i x) = baseMap p t x := congrFun (exists_copy p i).choose_spec x

private def unpack (z : CopiesSpace (copies p) (sample p)) : E := copyPoint p z.1.2 z.2
private lemma unpack_inj : Injective (unpack p) := by
  rintro ⟨⟨s, i⟩, x⟩ ⟨⟨t, j⟩, y⟩ eqn
  have hi : ConnectedComponents.mk (unpack p (incl (copies p) i x)) = i.val :=
    (copyHomeo p i x).property
  have hj : ConnectedComponents.mk (unpack p (incl (copies p) j y)) = j.val :=
    (copyHomeo p j y).property
  have he := hi.symm.trans ((congrArg ConnectedComponents.mk eqn).trans hj)
  have ht := i.property.symm.trans ((congrArg (Quotient.mk (sameType p)) he).trans j.property)
  subst t; obtain rfl : i = j := Subtype.ext he
  obtain rfl : x = y := (copyHomeo p i).injective (Subtype.ext eqn); rfl
private lemma unpack_surj : Surjective (unpack p) := by
  intro x; let c := ConnectedComponents.mk x; let t := Quotient.mk (sameType p) c
  let i : copies p t := ⟨c, rfl⟩; let y : piece c := ⟨x, rfl⟩
  exact ⟨incl (copies p) i ((copyHomeo p i).symm y),
    congrArg Subtype.val ((copyHomeo p i).apply_symm_apply y)⟩

private def sumChart [LocallyConnectedSpace E] : CopiesSpace (copies p) (sample p) ≃ₜ E := by
  apply IsHomeomorph.homeomorph (unpack p)
  refine ⟨continuous_sigma (fun c ↦ continuous_subtype_val.comp (copyHomeo p c.2).continuous),
    isOpenMap_sigma.mpr (fun c ↦ ?_), ⟨unpack_inj p, unpack_surj p⟩⟩
  have ho : IsOpen (piece c.2.val) :=
    (isOpen_discrete _).preimage ConnectedComponents.continuous_coe
  exact ho.isOpenMap_subtype_val.comp (copyHomeo p c.2).isOpenMap

private lemma chart_over [LocallyConnectedSpace E] :
    p ∘ sumChart p = copiesMap (copies p) (baseMap p) :=
  funext fun z ↦ copyPoint_over p z.1.2 z.2

private def conjDeck {B Y : Type*} [TopologicalSpace Y] {q : Y → B} {r : E → B}
    (H : Y ≃ₜ E) (he : r ∘ H = q) : deck q ≃* deck r where
  toFun g := ⟨(H.symm.trans g.val).trans H, funext fun e ↦ (congrFun he _).trans
    ((congrFun g.property _).trans ((congrFun he _).symm.trans
      (congrArg r (H.apply_symm_apply e))))⟩
  invFun g := ⟨(H.trans g.val).trans H.symm, funext fun e ↦ (congrFun he _).symm.trans
    ((congrArg r (H.apply_symm_apply _)).trans ((congrFun g.property _).trans (congrFun he e)))⟩
  left_inv g := by
    apply Subtype.ext; apply Homeomorph.ext; intro e
    change H.symm (H (g.val (H.symm (H e)))) = g.val e; simp
  right_inv g := by
    apply Subtype.ext; apply Homeomorph.ext; intro e
    change H (H.symm (g.val (H (H.symm e)))) = g.val e; simp
  map_mul' g h := by
    apply Subtype.ext; apply Homeomorph.ext; intro e
    change H (g.val (h.val (H.symm e))) = H (g.val (H.symm (H (h.val (H.symm e))))); simp

/- General form: the open components of a locally connected source suffice. -/
public def decomposition [LocallyConnectedSpace E] :
    (∀ t : Kind p, Factor (copies p t) (baseMap p t)) ≃* deck p :=
  (ofCopies (copies p) (baseMap p) (fun h he ↦ sepType p h he)).trans
    (conjDeck (sumChart p) (chart_over p))

/-- **How the wreath coordinates move a point of a disconnected total space.**

Choose identifications with a representative of each over-base component type of a map with
locally connected domain. In one type, write $(v,s)$ for the function of deck transformations
and the permutation of copies. A point with representative coordinate $a$ in copy $j$ lands in
copy $s(j)$ with representative coordinate $v(s(j))(a)$. Thus the local deck coordinate is
indexed by the destination, not the source.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, p. 57, for disconnected circle covers, and Proposition 1.39(b),
p. 71, for deck groups of connected covers. The pointwise action in the chosen identifications
is derived here. -/
public theorem on_copy [LocallyConnectedSpace E]
    (u : ∀ t : Kind p, Factor (copies p t) (baseMap p t))
    {t : Kind p} (i : copies p t) (x : sample p t) :
    (decomposition p u).val (copyPoint p i x) = copyPoint p ((u t).right i)
      ((u t).left ((u t).right i) • x) := by
  let a := incl (copies p) (A := sample p) i x
  change sumChart p ((push (copies p) (baseMap p) u).val ((sumChart p).symm ((sumChart p) a))) = _
  rw [Homeomorph.symm_apply_apply]; rfl

variable [TopologicalSpace X]

public theorem part_covering [LocallyPathConnectedSpace X] (hp : IsCoveringMap p)
    (c : ConnectedComponents E) : IsCoveringMap (part p c) := by
  have := hp.locallyPathConnectedSpace
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let h : piece (ConnectedComponents.mk x) ≃ₜ connectedComponent x :=
    Homeomorph.setCongr connectedComponents_preimage_singleton
  exact (hp.domRestrict_connectedComponent x).comp_homeomorph h

/-- **Deck groups of disconnected coverings split into wreath factors by component type.**

For an ordinary covering of a locally path-connected base, take the connected components
upstairs and group them by isomorphism as covers over that same base. With one representative
chosen in each type $t$, the full deck group is isomorphic to the product of
$D_t^{I_t}\rtimes\operatorname{Sym}(I_t)$, where $D_t$ is the representative's deck group and
$I_t$ indexes its copies. In particular, this allows arbitrary permutations within one type, not
just transformations acting on each component separately.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, p. 57, for disconnected circle covers, and Proposition 1.39(b),
p. 71, for deck groups of connected covers. The covering specialization, including permutations
of the copies, is derived here. -/
public def cover_equiv [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) :
    (∀ t : Kind p, Factor (copies p t) (baseMap p t)) ≃* deck p := by
  have := hp.locallyPathConnectedSpace; exact decomposition p

end Components

end ComponentDeck
