/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import MathlibExt.GraphTheory.GroupFlowReorientation
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic

/-!
# Group-valued flows and the flow polynomial

The edge type indexes labels, not endpoint pairs. No loopless assumption is needed for
the boundary homomorphism: a loop contributes once with each sign at the same vertex.
-/
namespace EndpointMapMultigraph.ModularFlow
open Finset SimpleGraph Function
variable {V E A : Type*} [Fintype E] [DecidableEq V] [AddCommGroup A]

private def collect {I J : Type*} [Fintype I] [DecidableEq J] (k : I → J) : (I → A) →+ (J → A) where
  toFun f j := ∑ i, if k i = j then f i else 0
  map_zero' := by ext; simp
  map_add' f g := by ext; simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]

/-- **Boundary of an abelian-group edge labeling.** For each vertex sum outgoing labels
and subtract the incoming labels. The edge type distinguishes parallel edges; a loop has
zero boundary regardless of its label. A zero-boundary labeling is a group flow.

Source: Beck and Zaslavsky, [*The number of nowhere-zero flows on graphs and signed graphs*, §1, (1.1), p. 2, and §3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for ordinary graphs. -/
public def boundary (t h : E → V) : (E → A) →+ (V → A) := collect t - collect h

private lemma collect_single {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (k : I → J) (i : I) (a : A) :
    collect k (Pi.single i a) = Pi.single (k i) a := by
  ext j; change (∑ l, if k l = j then Pi.single i a l else 0) = _
  rw [Finset.sum_eq_single i]; · simp [Pi.single_apply, eq_comm]
  · intro b _ ne; simp [Pi.single_eq_of_ne ne]
  · simp
private lemma decompose {I : Type*} [Fintype I] [DecidableEq I] (f : I → A) :
    ∑ i, Pi.single i (f i) = f := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]
private lemma collect_comp {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq K]
    (k : I → J) (l : J → K) (f : I → A) : collect l (collect k f) = collect (l ∘ k) f := by
  classical
  rw [← decompose f]; simp only [map_sum, collect_single, Function.comp_apply]
private lemma collect_id {I : Type*} [Fintype I] [DecidableEq I] (f : I → A) :
    collect id f = f := by
  ext; simp [collect]
private lemma collect_surj {I J : Type*} [Fintype I] [Finite J] [DecidableEq J]
    (k : I → J) (s : Surjective k) : Surjective (collect (A := A) k) := by
  classical
  let _ := Fintype.ofFinite J
  let r := surjInv s; have right := rightInverse_surjInv s
  intro b; refine ⟨collect r b, ?_⟩
  rw [collect_comp, show k ∘ r = id from funext right, collect_id]
private lemma boundary_single [DecidableEq E] (t h : E → V) (e : E) (a : A) :
    boundary t h (Pi.single e a) = Pi.single (t e) a - Pi.single (h e) a := by
  simp [boundary, collect_single]

private abbrev comp (t h : E → V) := (underlyingGraph t h).connectedComponentMk
omit [Fintype E] [DecidableEq V] in
private lemma same_comp (t h : E → V) (e : E) : comp t h (t e) = comp t h (h e) := by
  by_cases eq : t e = h e
  · rw [eq]
  · exact ConnectedComponent.sound (underlyingGraph_adj_of_ne t h eq).reachable
private abbrev atom {I : Type*} [DecidableEq I] (i : I) (a : A) : I → A := Pi.single i a
private lemma transport (t h : E → V) {x y : V} (same : comp t h x = comp t h y) (a : A) :
    atom x a - atom y a ∈ (boundary t h).range := by
  classical
  obtain ⟨p⟩ := ConnectedComponent.exact same; clear same; induction p with
  | nil => simp
  | @cons x z y edge q ih =>
    obtain ⟨_, e, pair⟩ := (underlyingGraph_adj _ _).mp edge
    have step : atom x a - atom z a ∈ (boundary t h).range := by
      rcases pair with ⟨lt, rt⟩ | ⟨lt, rt⟩
      · exact ⟨atom e a, by rw [boundary_single, lt, rt]⟩
      · exact ⟨-atom e a, by rw [map_neg, boundary_single, lt, rt, neg_sub]⟩
    simpa only [sub_add_sub_cancel] using (boundary (A := A) t h).range.add_mem step ih

private lemma exact_boundary [Fintype V] (t h : E → V)
    [DecidableEq (underlyingGraph t h).ConnectedComponent] :
    (boundary (A := A) t h).range = (collect (comp t h)).ker := by
  classical
  let k := comp t h; have surj : Surjective k := Quot.exists_rep
  let r := surjInv surj; have right : RightInverse r k := rightInverse_surjInv surj
  apply le_antisymm
  · rintro b ⟨f, rfl⟩; change collect k (collect t f - collect h f) = 0
    rw [map_sub, collect_comp, collect_comp]
    exact sub_eq_zero.mpr (congrArg (fun m => collect m f) (funext (same_comp t h)))
  · intro b hb; change collect k b = 0 at hb
    have shift (x : V) : atom x (b x) - atom (r (k x)) (b x) ∈ (boundary t h).range :=
      transport t h (right _).symm _
    have total := (boundary (A := A) t h).range.sum_mem (t := univ) (fun x _ => shift x)
    rw [sum_sub_distrib, decompose] at total
    have err : (∑ x, atom (r (k x)) (b x)) = collect r (collect k b) := by
      rw [collect_comp]; conv_rhs => rw [← decompose b, map_sum]
      simp only [collect_single, Function.comp_apply, atom]
    rw [err, hb, map_zero, sub_zero] at total; exact total

open Classical in
/-- **Which vertex demands can a group labeling realize?** A prescribed boundary is
attainable exactly when its entries sum to zero on every connected component, including
isolated vertices. No division or field structure on the label group is required.

Source: Beck and Zaslavsky, [§§1, 3, pp. 2, 6](https://arxiv.org/pdf/math/0309331v4#page=6), for the abelian-group conservation law. The demand criterion is not stated there and is
proved here from the incidence image. -/
public theorem demands [Fintype V] (t h : E → V) (b : V → A) :
    (∃ f, boundary t h f = b) ↔ ∀ c : (underlyingGraph t h).ConnectedComponent,
      ∑ x, (if (underlyingGraph t h).connectedComponentMk x = c then b x else 0) = 0 := by
  classical
  change b ∈ (boundary t h).range ↔ _; rw [exact_boundary]
  exact ⟨fun eq c => congrFun eq c, fun z => funext z⟩

private lemma cardinal_balance [Fintype V] [Fintype A] (t h : E → V) :
    Nat.card (boundary (A := A) t h).ker * (Fintype.card A) ^ Fintype.card V =
      (Fintype.card A) ^ (Fintype.card E + Nat.card (underlyingGraph t h).ConnectedComponent) := by
  classical
  let C := (underlyingGraph t h).ConnectedComponent; let _ : Fintype C := Fintype.ofFinite C
  let k := comp t h; have surj : Surjective k := Quot.exists_rep
  have e := AddSubgroup.card_ker_mul_card_range (boundary (A := A) t h)
  have v := AddSubgroup.card_ker_mul_card_of_surjective (f := collect (A := A) k)
    (collect_surj k surj)
  rw [exact_boundary] at e
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun] at e v ⊢
  rw [pow_add, ← v, ← mul_assoc, e]

/-- **Cycle rank of a labeled multigraph.** Take the edge count plus the number of connected
components minus the vertex count. Loops count as edges but do not merge components.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for the cyclomatic number. -/
public noncomputable def nullity [Fintype V] (t h : E → V) : ℕ :=
  Fintype.card E + Nat.card (underlyingGraph t h).ConnectedComponent - Fintype.card V

omit [DecidableEq V] in
/-- **Cycle-rank identity without truncated subtraction.** Adding back the vertex count
gives exactly the edge count plus the component count, including for empty graphs.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for the free flow dimension. -/
public theorem nullity_add [Fintype V] (t h : E → V) :
    nullity t h + Fintype.card V = Fintype.card E +
      Nat.card (underlyingGraph t h).ConnectedComponent := by
  classical
  have eq := cardinal_balance (A := ZMod 2) t h; rw [ZMod.card] at eq
  have pos : 0 < Nat.card (boundary (A := ZMod 2) t h).ker := Nat.card_pos
  have le : 2 ^ Fintype.card V ≤
      2 ^ (Fintype.card E + Nat.card (underlyingGraph t h).ConnectedComponent) :=
    eq ▸ Nat.le_mul_of_pos_left _ pos
  exact Nat.sub_add_cancel ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp le)

/-- **Number of unrestricted abelian-group flows.** On any finite ordinary multigraph
all group-valued flows, including the all-zero flow, number $q^{|E|+c-|V|}$ for a group
of order $q$. This does not assume that the group is cyclic or has odd order.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6); Sokal, [*The multivariate Tutte polynomial*, §2.4, proof of Theorem 2.4, p. 8](https://arxiv.org/pdf/math/0503607v1#page=8). -/
public theorem all_count [Fintype V] [Fintype A] (t h : E → V) :
    Nat.card (boundary (A := A) t h).ker = (Fintype.card A) ^ nullity t h := by
  have eq := cardinal_balance (A := A) t h; rw [← nullity_add t h, pow_add] at eq
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos _) eq

private lemma fiber_ker {I J : Type*} [AddCommGroup I] [AddCommGroup J] (g : I →+ J) (x : I) :
    Nat.card {f : I // g f = g x} = Nat.card g.ker := Nat.card_congr
      (⟨fun f => ⟨f.val - x, by simpa [AddMonoidHom.mem_ker, map_sub] using sub_eq_zero.mpr f.prop⟩,
        fun z => ⟨z.val + x, by rw [map_add, AddMonoidHom.mem_ker.mp z.prop, zero_add]⟩,
        fun _ => Subtype.ext (sub_add_cancel ..),
        fun _ => Subtype.ext (add_sub_cancel_right ..)⟩ : _ ≃ _)

open Classical in
/-- **Number of flows with specified boundary.** A component-balanced demand has as many
solutions as zero demand; every other demand has none. Each nonempty fiber is a translate
of the flow group.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for unrestricted flow counts. The count for a prescribed boundary is not stated there and is
proved here by adding a particular labeling. -/
public theorem fiber_count [Fintype V] [Fintype A] (t h : E → V) (b : V → A) :
    Nat.card {f : E → A // boundary t h f = b} =
      if b ∈ (boundary t h).range then (Fintype.card A) ^ nullity t h else 0 := by
  classical
  split_ifs with possible
  · obtain ⟨x, rfl⟩ := possible; exact (fiber_ker _ _).trans (all_count t h)
  · have : IsEmpty {f : E → A // boundary t h f = b} := ⟨fun f => possible ⟨f.val, f.prop⟩⟩; simp

private abbrev subTail (t : E → V) (S : Finset E) := fun e : S => t e.val

/-- **Rank of a retained edge set.** Only labels in the chosen edge set remain, but all
vertices remain in the graph. In particular isolated vertices are counted by the component
term. Parallel edge labels in the retained set remain distinct.

Source: Sokal, [§2.4, (2.24a), p. 8](https://arxiv.org/pdf/math/0503607v1#page=8), using the cyclomatic number of the retained spanning subgraph. -/
public noncomputable def rankOn [Fintype V] (t h : E → V) (S : Finset E) : ℕ :=
  nullity (fun e : S => t e.val) (fun e : S => h e.val)
private def liftZero {S : Finset E} [DecidableEq E] (f : S → A) : E → A :=
  fun e => if he : e ∈ S then f ⟨e, he⟩ else 0
omit [Fintype E] in
private lemma collect_val {S : Finset E} [DecidableEq E] (f : S → A) :
    collect Subtype.val f = liftZero f := by
  ext e; change (∑ j : S, if j.val = e then f j else 0) = _
  by_cases z : e ∈ S
  · rw [Finset.sum_eq_single (⟨e, z⟩ : S)]; · simp [liftZero, z]
    · intro j _ ne; simp [show j.val ≠ e from fun eq => ne (Subtype.ext eq)]
    · simp
  · have none (j : S) : j.val ≠ e := fun eq => z (eq ▸ j.prop); simp [none, liftZero, z]
private lemma lift_boundary [DecidableEq E] (t h : E → V) {S : Finset E} (f : S → A) :
    boundary t h (liftZero f) = boundary (subTail t S) (subTail h S) f := by
  simp only [← collect_val, boundary, AddMonoidHom.sub_apply, collect_comp]; rfl
private def restrict_equiv [DecidableEq E] (t h : E → V) (b : V → A) (S : Finset E) :
    {f : E → A // boundary t h f = b ∧ ∀ e ∉ S, f e = 0} ≃
      {g : S → A // boundary (subTail t S) (subTail h S) g = b} := by
  have extS (f : E → A) (off : ∀ e ∉ S, f e = 0) : liftZero (S := S) (fun j => f j.val) = f := by
    funext j; by_cases inS : j ∈ S <;> simp [liftZero, inS, off]
  refine ⟨fun f => ⟨fun j => f.val j.val, ?_⟩, fun g => ⟨liftZero g.val, ?_, ?_⟩, ?_, ?_⟩
  · rw [← lift_boundary, extS _ f.prop.2]; exact f.prop.1
  · rw [lift_boundary]; exact g.prop
  · intro j hj; simp [liftZero, hj]
  · intro f; exact Subtype.ext (extS f.val f.prop.2)
  · intro g; apply Subtype.ext; funext j; simp [liftZero, j.prop]

/-- **Flows supported inside a specified edge set.** Forcing every other label to zero
leaves exactly $q^{r(S)}$ possibilities. This counts also flows whose support is smaller than
$S$; exact and full supports require inclusion–exclusion.

Source: Sokal, [§2.4, proof of Theorem 2.4, p. 8](https://arxiv.org/pdf/math/0503607v1#page=8), for the zero-extension bijection. -/
public theorem supported_count [Fintype V] [Fintype A] (t h : E → V) (S : Finset E) :
    Nat.card {f : E → A // boundary t h f = 0 ∧ ∀ e ∉ S, f e = 0} =
      (Fintype.card A) ^ rankOn t h S := by
  classical
  rw [Nat.card_congr (restrict_equiv t h 0 S)]; exact all_count _ _

private def flow_on {t h : E → V} (S : Finset E) (f : (boundary (A := A) t h).ker) : Prop :=
  ∀ e ∉ S, f.val e = 0
private lemma filter_count [Fintype A] [Fintype V] (t h : E → V) (S : Finset E) :
    Nat.card {f : (boundary (A := A) t h).ker // flow_on S f} =
      (Fintype.card A) ^ rankOn t h S := by
  let e : {f : (boundary (A := A) t h).ker // flow_on S f} ≃
      {f : E → A // boundary t h f = 0 ∧ ∀ e ∉ S, f e = 0} :=
    ⟨fun f => ⟨f.val.val, f.val.prop, f.prop⟩, fun f => ⟨⟨f.val, f.prop.1⟩, f.prop.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact (Nat.card_congr e).trans (supported_count t h S)

/-- **Sokal's multivariate flow identity.** Give each zero edge of a group flow the factor
$1+u_e$ and each nonzero edge factor one. The weighted sum depends on the coefficient group
only through its order: sum over marked edge sets the product of their weights times the
number of unrestricted flows on the remaining edges. No division by a weight or group order
is needed; the weights may lie in any commutative semiring.

Source: A. D. Sokal, [*The multivariate Tutte polynomial (alias Potts model) for graphs and matroids*, §2.4, (2.21) and (2.24a), pp. 7–8](https://arxiv.org/pdf/math/0503607v1#page=8). -/
public theorem multivariate {R : Type*} [CommSemiring R] [Fintype V] [Fintype A]
    [DecidableEq A] [DecidableEq E]
    (t h : E → V) [Fintype (boundary (A := A) t h).ker] (u : E → R) :
    (∑ f : (boundary (A := A) t h).ker, ∏ e, (1 + if f.val e = 0 then u e else 0)) =
      ∑ T : Finset E, (Fintype.card A : R) ^ rankOn t h Tᶜ * ∏ e ∈ T, u e := by
  classical
  simp_rw [Finset.prod_one_add]; rw [Finset.sum_comm]; simp only [Finset.powerset_univ]
  apply sum_congr rfl; intro T _
  have term (f : (boundary (A := A) t h).ker) : (∏ e ∈ T, if f.val e = 0 then u e else 0) =
      if flow_on Tᶜ f then ∏ e ∈ T, u e else 0 := by
    by_cases ok : flow_on Tᶜ f
    · rw [ite_eq_left ok]; apply prod_congr rfl; intro e he; simp [ok _ (by simpa using he)]
    · rw [ite_eq_right ok]; unfold flow_on at ok; push Not at ok; obtain ⟨e, he, ne⟩ := ok
      apply prod_eq_zero (i := e) (by simpa using he); simp [ne]
  simp_rw [term]; rw [← sum_filter, sum_const, nsmul_eq_mul]
  have count := filter_count (A := A) t h Tᶜ
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_pow] using
    congrArg (fun n : ℕ => (n : R) * ∏ e ∈ T, u e) count

/-- **Integral polynomial of a labeled multigraph.** For each retained edge set take the
monomial whose exponent is its cycle rank, with sign $(-1)$ raised to the number of deleted
edges. This is the ordinary modular flow polynomial, not the different polynomial counting
bounded integer labelings. Parallel edges are separate subset choices and loops have rank one.

Source: Sokal, [§2.4, (2.23) and (2.24a), pp. 7–8](https://arxiv.org/pdf/math/0503607v1#page=8), at weights $-1$; Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), crediting Tutte. -/
public noncomputable def polynomial [Fintype V] (t h : E → V) : Polynomial ℤ :=
  ∑ S : Finset E, Polynomial.C ((-1 : ℤ) ^ (Fintype.card E - S.card)) * Polynomial.X ^ rankOn t h S

omit [DecidableEq V] in
/-- **The flow subset expansion in any commutative ring.** Evaluate the integer polynomial
at $x$ by the signed sum of $x^{|S|+c(S)-|V|}$ over spanning edge subsets.

Source: Sokal, [§2.4, (2.23)–(2.24), pp. 7–8](https://arxiv.org/pdf/math/0503607v1#page=8). -/
public theorem evaluate {R : Type*} [CommRing R] [Fintype V] (t h : E → V) (x : R) :
    (polynomial t h).eval₂ (Int.castRingHom R) x =
      ∑ S : Finset E, (-1 : R) ^ (Fintype.card E - S.card) * x ^ rankOn t h S := by
  classical
  simp [polynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

/-- **Tutte's modular flow counting theorem.** For an ordinary finite multigraph and an
arbitrary finite abelian group of order $q$, evaluation at $q$ counts exactly the nowhere-zero
conserved edge labelings. The conclusion includes loops, parallel edges, isolated vertices,
the empty edge type and the trivial group.

Source: Tutte, as stated by Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6); Sokal, [§2.4, Theorem 2.4, (2.21)–(2.24), pp. 7–8](https://arxiv.org/pdf/math/0503607v1#page=7). -/
public theorem tutte [Fintype V] [Fintype A] (t h : E → V) :
    (polynomial t h).eval (Fintype.card A : ℤ) =
      (Nat.card {f : E → A // boundary t h f = 0 ∧ ∀ e, f e ≠ 0} : ℤ) := by
  classical
  let _ := Fintype.ofFinite ((boundary (A := A) t h).ker)
  have weighted := multivariate (A := A) t h (fun _ => (-1 : ℤ))
  let K := (boundary (A := A) t h).ker
  have prod (f : K) : (∏ e, (1 + if f.val e = 0 then (-1 : ℤ) else 0)) =
      if ∀ e, f.val e ≠ 0 then 1 else 0 := by
    by_cases all : ∀ e, f.val e ≠ 0
    · simp [all]
    · rw [ite_eq_right all]; push Not at all; obtain ⟨e, he⟩ := all
      apply prod_eq_zero (mem_univ e); simp [he]
  simp_rw [prod] at weighted; rw [← sum_filter] at weighted
  simp only [sum_const, nsmul_eq_mul, mul_one, prod_const] at weighted
  let eqv : {f : K // ∀ e, f.val e ≠ 0} ≃ {f : E → A // boundary t h f = 0 ∧ ∀ e, f e ≠ 0} :=
    ⟨fun f => ⟨f.val.val, f.val.prop, f.prop⟩, fun f => ⟨⟨f.val, f.prop.1⟩, f.prop.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype, weighted]
  have val := evaluate t h (Fintype.card A : ℤ)
  rw [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int ..] at val
  rw [← Polynomial.eval₂_id] ; rw [val]
  apply Fintype.sum_equiv (⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩ : Finset E ≃ Finset E) _ _
  intro S; change _ = _ ^ rankOn t h Sᶜᶜ * (-1 : ℤ) ^ Sᶜ.card; simp [mul_comm, Finset.card_compl]

/-- **Equal-order groups have equal nowhere-zero counts.** The group structure beyond its
order has no effect on the number of nowhere-zero modular flows, even for nonisomorphic
abelian groups of the same order.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), on Tutte's group-independence theorem. -/
public theorem group_independent {B : Type*} [AddCommGroup B] [Fintype B] [Finite V] [Fintype A]
    (t h : E → V) (same : Fintype.card A = Fintype.card B) :
    Nat.card {f : E → A // boundary t h f = 0 ∧ ∀ e, f e ≠ 0} =
      Nat.card {f : E → B // boundary t h f = 0 ∧ ∀ e, f e ≠ 0} := by
  let _ := Fintype.ofFinite V
  have k := tutte (A := A) t h; rw [same, tutte] at k; exact_mod_cast k.symm

omit [Fintype E] [DecidableEq V] in
private lemma spanning_eq (t h : E → V) (S : Finset E) (ends : E → Sym2 V)
    (ok : ∀ e, ends e = s(t e, h e)) :
    underlyingGraph (subTail t S) (subTail h S) =
      SimpleGraph.fromRel (fun x y => ∃ e ∈ S, ends e = s(x, y)) := by
  ext x y; rw [underlyingGraph_adj, SimpleGraph.fromRel_adj]; constructor
  · rintro ⟨ne, e, p | p⟩
    · exact ⟨ne, Or.inl ⟨e.val, e.prop, by rw [ok]; exact Sym2.eq_iff.mpr (Or.inl p)⟩⟩
    · exact ⟨ne, Or.inl ⟨e.val, e.prop, by rw [ok]; exact Sym2.eq_iff.mpr (Or.inr p)⟩⟩
  · rintro ⟨ne, ⟨e, he, p⟩ | ⟨e, he, p⟩⟩
    · exact ⟨ne, ⟨e, he⟩, Sym2.eq_iff.mp ((ok e).symm.trans p)⟩
    · rw [Sym2.eq_swap (a := y) (b := x)] at p
      exact ⟨ne, ⟨e, he⟩, Sym2.eq_iff.mp ((ok e).symm.trans p)⟩

omit [DecidableEq V] in
/-- **Unordered-endpoint subset formula.** The same integer polynomial evaluates to the
subset expression on an unordered endpoint map. Its spanning graph has all vertices, with
adjacency from the retained unordered pairs. Loops and multiplicities affect the edge count,
not the meaning of connectedness. This formula uses no chosen orientation on its right side.

Source: Sokal, [§2, (2.1)–(2.3), p. 3 and §2.4, (2.24a), p. 8](https://arxiv.org/pdf/math/0503607v1#page=8). -/
public theorem endpoints {R : Type*} [CommRing R] [Fintype V] (t h : E → V) (ends : E → Sym2 V)
    (ok : ∀ e, ends e = s(t e, h e)) (x : R) :
    (polynomial t h).eval₂ (Int.castRingHom R) x =
      ∑ S : Finset E, (-1 : R) ^ (Fintype.card E - S.card) *
      x ^ (S.card + Nat.card
        (SimpleGraph.fromRel (fun a b => ∃ e ∈ S, ends e = s(a, b))).ConnectedComponent -
        Fintype.card V) := by
  rw [evaluate]; apply sum_congr rfl; intro S _
  unfold rankOn nullity; rw [Fintype.card_coe, ← spanning_eq t h S ends ok]

omit [DecidableEq V] in
/-- **Reorientation invariance of the entire polynomial.** Changing the two endpoint maps
without changing any unordered endpoint pair leaves the polynomial unchanged, including
for loop labels. No division or interpolation from positive evaluations is needed.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for orientation conventions; Sokal, [§2.4, p. 7](https://arxiv.org/pdf/math/0503607v1#page=7). -/
public theorem reorient [Fintype V] (t h t' h' : E → V) (eq : ∀ e, s(t e, h e) = s(t' e, h' e)) :
    polynomial t h = polynomial t' h' := by
  unfold polynomial; apply sum_congr rfl; intro S _
  have g := (spanning_eq t h S _ (fun _ => rfl)).trans (spanning_eq t' h' S _ eq).symm
  change _ * Polynomial.X ^
    (_ + Nat.card (underlyingGraph (subTail t S) (subTail h S)).ConnectedComponent - _) = _
  rw [g]; rfl

/-- **Counting nowhere-zero flows on an edge orientation.** For an orientation of an
edge-indexed loopless multigraph, Tutte's polynomial counts exactly the labelings satisfying
the original oriented group-flow and nonzero predicates.

Source: Beck and Zaslavsky, [§1, (1.1), p. 2, and §3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for the conservation definition and Tutte's theorem. -/
public theorem orientation_count [Fintype V] [Fintype A] {G : SimpleGraph.EdgeIndexedMultigraph V E}
    (o : G.EdgeOrientation) : (polynomial o.tail o.head).eval (Fintype.card A : ℤ) =
      (Nat.card {f : E → A // o.IsNowhereZeroFlow f} : ℤ) := by
  rw [tutte]; congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro f
  have eq : boundary o.tail o.head f = 0 ↔ o.IsGroupFlow f := by
    change (collect o.tail f - collect o.head f = 0) ↔ _; rw [sub_eq_zero, funext_iff]
    simp only [collect, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      EdgeIndexedMultigraph.EdgeOrientation.IsGroupFlow, sum_filter]
  exact and_congr_left (fun _ => eq)

/-- **A finite modular-flow counter.** Enumerate the group labels on the distinct edge
indices, rejecting zero labels and any failure of conservation. This direct enumeration is a
small-graph checker, not a claim about efficient polynomial evaluation.

Source: Beck and Zaslavsky, [§1, (1.1), p. 2](https://arxiv.org/pdf/math/0309331v4#page=2). -/
@[expose] public def count (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype V] [DecidableEq E]
    (t h : E → V) : ℕ := (univ.filter (fun f : E → A => (∀ e, f e ≠ 0) ∧ ∀ v,
      (∑ e ∈ univ.filter (fun e => t e = v), f e) = ∑ e ∈ univ.filter (fun e => h e = v), f e)).card

/-- **Soundness of finite modular-flow enumeration.** With a finite coefficient group, the
integer result of the edge-label counter is the polynomial's value at the group's order.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for Tutte's modular flow polynomial. -/
public theorem count_spec [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq E] (t h : E → V) :
    (count A t h : ℤ) = (polynomial t h).eval (Fintype.card A : ℤ) := by
  classical
  rw [tutte, Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; apply congrArg Finset.card
  ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sum_filter]
  change (_ ∧ _) ↔ (collect t f - collect h f = 0 ∧ _)
  rw [sub_eq_zero, funext_iff, and_comm]; rfl

private lemma extend_fixed (t h : E → V) (b : V → A) (S : Finset E) (g : E → A) :
    Nat.card {f : E → A // boundary t h f = b ∧ ∀ e ∉ S, f e = g e} =
      Nat.card {f : E → A // boundary t h f = b - boundary t h g ∧ ∀ e ∉ S, f e = 0} := by
  apply Nat.card_congr; refine ⟨fun f => ⟨f.val - g, ?_, ?_⟩, fun f => ⟨f.val + g, ?_, ?_⟩, ?_, ?_⟩
  · rw [map_sub, f.prop.1]
  · intro e he; simp [f.prop.2 e he]
  · rw [map_add, f.prop.1, sub_add_cancel]
  · intro e he; simp [f.prop.2 e he]
  · intro f; exact Subtype.ext (sub_add_cancel ..)
  · intro f; exact Subtype.ext (add_sub_cancel_right ..)

open Classical in
/-- **Extending fixed partial edge labels.** Prescribe all edges outside a free set $S$ and
a target boundary. Subtract the boundary of any completion of the fixed labels. There are
exactly $q^{r(S)}$ extensions when this residual demand sums to zero on every component of
the free subgraph, and none otherwise. Labels on free edges may be zero.

Source: Sokal, [§2.4, proof of Theorem 2.4, p. 8](https://arxiv.org/pdf/math/0503607v1#page=8), for restricting supported flows. The affine extension is not stated there and is proved here
by translating the boundary. -/
public theorem partial_extension [Fintype V] [Fintype A] (t h : E → V) (b : V → A)
    (S : Finset E) (g : E → A) :
    Nat.card {f : E → A // boundary t h f = b ∧ ∀ e ∉ S, f e = g e} =
      if ∀ c : (underlyingGraph (fun e : S => t e.val) (fun e : S => h e.val)).ConnectedComponent,
        ∑ x, (if (underlyingGraph (fun e : S => t e.val)
          (fun e : S => h e.val)).connectedComponentMk x = c then
          (b - boundary t h g) x else 0) = 0
      then (Fintype.card A) ^ rankOn t h S else 0 := by
  classical
  rw [extend_fixed, Nat.card_congr (restrict_equiv ..), fiber_count]
  congr 1; apply propext; exact demands ..

private lemma pin [DecidableEq E] (t h : E → V) (e : E) (a : A) :
    Nat.card {f : E → A // boundary t h f = 0 ∧ f e = a} =
    Nat.card {g : ↥(univ.erase e) → A //
      boundary (subTail t (univ.erase e)) (subTail h (univ.erase e)) g =
      atom (h e) a - atom (t e) a} := by
  let S := univ.erase e
  let p : E → A := Pi.single e a
  have off (f : E → A) : f e = a ↔ ∀ j ∉ S, f j = p j := by
    constructor
    · intro eq j no; have same : j = e := by simpa [S] using no
      subst j; simpa [p] using eq
    · intro eq; simpa [p] using eq e (by simp [S])
  have fromPin := Nat.card_congr (Equiv.subtypeEquivRight
    (fun f => and_congr_right (a := boundary t h f = 0) (fun _ => off f)))
  rw [fromPin, extend_fixed, Nat.card_congr (restrict_equiv ..)]
  simp [p, boundary_single, atom, S]

open Classical in
/-- **Distribution of a prescribed edge label.** Prescribing value $a$ at a single edge
leaves exactly $q^{r(E-e)}$ flows when $a=0$ or the two ends remain connected without that
edge. Otherwise there are none. Thus a bridge carries only zero, while every value on a
nonbridge occurs equally often, even for a loop. Other edges may have zero labels.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for flow counts and isthmuses. This fiber refinement is not stated there and is proved here
from the incidence calculation on deletion. -/
public theorem edge_fiber [Fintype V] [Fintype A] [DecidableEq E] (t h : E → V) (e : E) (a : A) :
    Nat.card {f : E → A // boundary t h f = 0 ∧ f e = a} =
    if (underlyingGraph (fun j : ↥(univ.erase e) => t j.val)
        (fun j : ↥(univ.erase e) => h j.val)).Reachable (t e) (h e) ∨ a = 0
      then (Fintype.card A) ^ rankOn t h (univ.erase e) else 0 := by
  classical
  let S := univ.erase e; let k := comp (subTail t S) (subTail h S)
  rw [pin, fiber_count]; congr 1; apply propext
  rw [exact_boundary]; change collect k (atom (h e) a - atom (t e) a) = 0 ↔ _
  rw [map_sub, collect_single, collect_single, sub_eq_zero, ← ConnectedComponent.eq]
  by_cases same : k (t e) = k (h e)
  · change _ ↔ k (t e) = k (h e) ∨ _; simp [same]
  · change _ ↔ k (t e) = k (h e) ∨ _; simp only [same, false_or]; constructor
    · intro eq; have atH := congrFun eq (k (h e))
      simpa [Pi.single_apply, same, Ne.symm same] using atH
    · rintro rfl; simp

/-- **Edge-set exact support.** The number of flows whose nonzero labels occur exactly on
$S$ is the flow polynomial of the spanning restriction to $S$, evaluated at the group order.
Different edge subsets are never identified, including parallel edges with the same endpoints.

Source: Sokal, [§2.4, proof of Theorem 2.4, p. 8](https://arxiv.org/pdf/math/0503607v1#page=8), restricting a flow to its support. -/
public theorem exact_support [Fintype V] [Fintype A] (t h : E → V) (S : Finset E) :
    (Nat.card {f : E → A // boundary t h f = 0 ∧ ∀ e, f e ≠ 0 ↔ e ∈ S} : ℤ) =
      (polynomial (fun e : S => t e.val) (fun e : S => h e.val)).eval (Fintype.card A : ℤ) := by
  classical
  rw [tutte]; congr 1; apply Nat.card_congr
  let r := restrict_equiv t h (0 : V → A) S
  refine ⟨fun f => ⟨fun j => f.val j.val, ?_, ?_⟩, fun g => ⟨liftZero g.val, ?_, ?_⟩, ?_, ?_⟩
  · exact (r ⟨f.val, f.prop.1, fun j hj => by by_contra k; exact hj ((f.prop.2 j).mp k)⟩).prop
  · intro j; exact (f.prop.2 j.val).mpr j.prop
  · rw [lift_boundary]; exact g.prop.1
  · intro j; by_cases hj : j ∈ S <;> simp [liftZero, hj, g.prop.2]
  · intro f; apply Subtype.ext; funext j; by_cases hj : j ∈ S
    · simp [liftZero, hj]
    · change (if he : j ∈ S then f.val (⟨j, he⟩ : S).val else 0) = f.val j
      rw [dite_eq_right hj]; exact not_ne_iff.mp (fun k => hj ((f.prop.2 j).mp (Ne.symm k)))
  · intro g; apply Subtype.ext; funext j; simp [liftZero, j.prop]

/-- **Binary verification of a cycle-rank table.** On each retained edge set a valid rank
entry $r$ predicts exactly $2^r$ conserved binary labelings. The test enumerates these
labelings, without trusting a supplied component count or using real matrix rank.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for the total-flow formula, specialized to the two-element group. -/
@[expose] public def rankCheck [Fintype V] [DecidableEq E] (t h : E → V)
    (r : Finset E → ℕ) : Bool :=
  decide (∀ S : Finset E, ((univ : Finset (S → ZMod 2)).filter fun f => ∀ v,
    (∑ e ∈ univ.filter (fun e : S => t e.val = v), f e) =
      ∑ e ∈ univ.filter (fun e : S => h e.val = v), f e).card = 2 ^ (r S))

/-- **Correctness of a verified cycle-rank table.** Passing the binary counter is equivalent
to every entry being the cycle rank of the specified spanning restriction. A passing table
can replace connected-component computations when evaluating the integer polynomial.

Source: Sokal, [§2.4, p. 8](https://arxiv.org/pdf/math/0503607v1#page=8), for the unrestricted count on each spanning subset. -/
public theorem rankCheck_spec [Fintype V] [DecidableEq E] (t h : E → V) (r : Finset E → ℕ) :
    rankCheck t h r = true ↔ r = rankOn t h := by
  classical
  simp only [rankCheck, decide_eq_true_eq]; rw [funext_iff]; apply forall_congr'; intro S
  have cnt := all_count (A := ZMod 2) (subTail t S) (subTail h S)
  rw [ZMod.card, Nat.card_eq_fintype_card] at cnt
  have ker : Fintype.card (boundary (A := ZMod 2) (subTail t S) (subTail h S)).ker =
      ((univ : Finset (S → ZMod 2)).filter fun f => ∀ v,
       (∑ e ∈ univ.filter (fun e : S => t e.val = v), f e) =
         ∑ e ∈ univ.filter (fun e : S => h e.val = v), f e).card := by
    rw [Fintype.card_subtype]; apply congrArg Finset.card; ext f
    simp only [mem_filter, mem_univ, true_and, AddMonoidHom.mem_ker,
      boundary, AddMonoidHom.sub_apply, sub_eq_zero, funext_iff,
      collect, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_filter]
  rw [← ker, cnt]; change (2 : ℕ) ^ rankOn t h S = 2 ^ (r S) ↔ _
  rw [pow_right_inj₀ (by decide : 0 < (2 : ℕ)) (by decide : (2 : ℕ) ≠ 1)]; exact eq_comm

/-- **Signed rank histogram for a polynomial coefficient.** For any table passing the binary
rank test, group all subsets of rank $k$ by the parity of their number of deleted edges.
Their signed count is precisely the integer coefficient of degree $k$. In particular, the
certificate determines the polynomial without testing a selection of group orders.

Source: Sokal, [§2.4, (2.23)–(2.24a), pp. 7–8](https://arxiv.org/pdf/math/0503607v1#page=8), by coefficient extraction after setting each edge weight to $-1$. -/
public theorem coefficient [Fintype V] [DecidableEq E] (t h : E → V) {r : Finset E → ℕ}
    (ok : rankCheck t h r = true) (k : ℕ) : (polynomial t h).coeff k =
      ∑ S : Finset E, if k = r S then (-1 : ℤ) ^ (Fintype.card E - S.card) else 0 := by
  rw [(rankCheck_spec t h r).mp ok]
  simp only [polynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]

private abbrev linked [DecidableEq E] (t h : E → V) (e : E) :=
  (underlyingGraph (subTail t (univ.erase e)) (subTail h (univ.erase e))).Reachable (t e) (h e)
private lemma bridge_zero [Finite V] [Finite A] [DecidableEq E] (t h : E → V) {e}
    (bridge : ¬linked t h e)
    {f : E → A} (flow : boundary t h f = 0) : f e = 0 := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite A
  by_contra ne
  have eq := edge_fiber t h e (f e); rw [ite_eq_right (not_or.mpr ⟨bridge, ne⟩)] at eq
  have : Nonempty {g : E → A // boundary t h g = 0 ∧ g e = f e} := ⟨⟨f, flow, rfl⟩⟩
  exact (Nat.ne_of_gt Nat.card_pos) eq

/-- **A binary certificate for a nonvanishing flow polynomial.** If no edge separates
its own ends after deletion, a nowhere-zero flow exists with values in a product of binary
groups, one coordinate per edge. Conversely any such flow forces each edge's ends to remain
connected. The group size here is sufficient, not a proposed sharp flow bound.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for modular flows and the isthmus condition. The product certificate is not stated there and is proved here by combining single-edge
fibers. -/
public theorem binary_certificate [Finite V] [DecidableEq E] (t h : E → V) :
    (∀ e, (underlyingGraph (fun i : ↥(univ.erase e) => t i.val)
      (fun i : ↥(univ.erase e) => h i.val)).Reachable (t e) (h e)) ↔
    ∃ f : E → E → ZMod 2, boundary t h f = 0 ∧ ∀ e, f e ≠ 0 := by
  classical
  constructor
  · intro noBridge
    let _ := Fintype.ofFinite V
    have localFlow (e : E) : ∃ g : E → ZMod 2, boundary t h g = 0 ∧ g e = 1 := by
      have fibe := edge_fiber t h e (1 : ZMod 2); rw [ite_eq_left (Or.inl (noBridge e))] at fibe
      have pos := Nat.card_pos_iff.mp (show 0 < Nat.card _ from fibe ▸ pow_pos Fintype.card_pos _)
      obtain ⟨g⟩ := pos.1; exact ⟨_, g.prop⟩
    choose g ok one using localFlow
    refine ⟨fun e i => g i e, ?_, ?_⟩
    · ext v i
      have sum (m : E → V) : collect m (fun e j => g j e) v i = collect m (g i) v := by
        change (∑ e, if m e = v then (fun j => g j e) else 0) i = _
        rw [Finset.sum_apply]; apply sum_congr rfl; intro e _; split_ifs <;> rfl
      change collect t (fun e j => g j e) v i - collect h (fun e j => g j e) v i = 0
      rw [sum, sum]; exact congrFun (ok i) v
    · intro e eq; have bad := congrFun eq e; change g e e = 0 at bad
      rw [one] at bad; exact one_ne_zero bad
  · rintro ⟨f, ok, nz⟩ e; by_contra fail; exact nz e (bridge_zero t h fail ok)

omit [DecidableEq V] in
/-- **When the modular flow polynomial vanishes.** It is the zero polynomial exactly when
some edge is a bridge in the edge-labeled sense: deleting that single label disconnects its
two endpoints. This is not the condition that a pair be a bridge in the simple graph obtained
by forgetting parallel edges. A loop never passes the bridge test.

Source: Beck and Zaslavsky, [§3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for isthmuses and modular group-flow counts. The equivalence is not stated there and is proved
here; nonvanishing is witnessed by the binary product group. -/
public theorem zero_iff_bridge [Fintype V] [DecidableEq E] (t h : E → V) :
    polynomial t h = 0 ↔ ∃ e, ¬(underlyingGraph (fun i : ↥(univ.erase e) => t i.val)
      (fun i : ↥(univ.erase e) => h i.val)).Reachable (t e) (h e) := by
  classical
  constructor
  · intro zero; by_contra! all
    obtain ⟨f, ok, nz⟩ := (binary_certificate t h).mp all
    have : Nonempty {f : E → E → ZMod 2 // boundary t h f = 0 ∧ ∀ e, f e ≠ 0} := ⟨⟨f, ok, nz⟩⟩
    have cnt := tutte (A := E → ZMod 2) t h; rw [zero, Polynomial.eval_zero] at cnt
    exact (Nat.ne_of_gt Nat.card_pos) (Int.natCast_eq_zero.mp cnt.symm)
  · rintro ⟨e, bridge⟩; apply Polynomial.eq_zero_of_infinite_isRoot
    let k (n : ℕ) : ℤ := (n : ℤ) + 1
    apply (Set.infinite_range_of_injective (f := k) (by intro n m eq; dsimp [k] at eq; omega)).mono
    rintro _ ⟨n, rfl⟩
    have empty : IsEmpty {f : E → ZMod (n + 1) // boundary t h f = 0 ∧ ∀ e, f e ≠ 0} :=
      ⟨fun f => f.prop.2 e (bridge_zero t h bridge f.prop.1)⟩
    have eq := tutte (A := ZMod (n + 1)) t h; simpa [k, Polynomial.IsRoot, ZMod.card] using eq

end EndpointMapMultigraph.ModularFlow
