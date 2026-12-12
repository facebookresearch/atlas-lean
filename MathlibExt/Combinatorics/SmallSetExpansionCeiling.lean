/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A finite ceiling on small-set vertex expansion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3(1)–(3), p. 122. The exercise asks for a regular-tree comparison and an
asymptotic upper bound for directed graphs. Here a finite port-bijection model admits a direct
algorithm with a proved bound at each size. No infinite-tree lifting assertion is made.
-/

@[expose] public section
namespace Combinatorics.SmallSetExpansionCeiling
open Finset
variable {X Y K : Type*} [Fintype K] [DecidableEq Y]

/-- **Targets of one row.** A bijection between pairs of vertices and ports specifies a
regular bipartite multigraph of the same degree on both sides, with finite port set $K$.
The row at a left vertex collects the distinct right endpoints, not their multiplicities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3, p. 122, asks about upper limits to vertex expansion. The port representation
for the direct finite argument is used here. -/
def row (P : (X × K) ≃ (Y × K)) (x : X) : Finset Y := univ.image fun i ↦ (P (x,i)).1

/-- **Neighborhood of a finite set of source vertices.** With finitely many ports and
recognizable target equality, take the union of the target sets of all chosen rows.
This definition works even if the underlying vertex types are not finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3, p. 122, uses vertex rather than edge expansion. The union notation is defined
here. -/
def neighborhood (P : (X × K) ≃ (Y × K)) (S : Finset X) : Finset Y := S.biUnion (row P)

private lemma row_le (P : (X × K) ≃ (Y × K)) (x : X) : (row P x).card ≤ Fintype.card K :=
  card_image_le.trans_eq (card_univ : (univ : Finset K).card = _)

private lemma closed_card (P : (X × K) ≃ (Y × K)) (S : Finset X) (hD : 0 < Fintype.card K)
    (h : ∀ x ∉ S, Disjoint (row P x) (neighborhood P S)) :
    (neighborhood P S).card = S.card := by
  classical
  let U := (univ : Finset K)
  have maps : (S ×ˢ U).map P.toEmbedding = neighborhood P S ×ˢ U := by
    ext z
    simp only [mem_map_equiv,mem_product,U,mem_univ,and_true]
    constructor
    · intro hz; apply mem_biUnion.mpr; refine ⟨(P.symm z).1,hz,mem_image.mpr ?_⟩
      refine ⟨(P.symm z).2,mem_univ _,?_⟩; simp
    · intro hz; by_contra bad
      have hr : z.1 ∈ row P (P.symm z).1 := by
        apply mem_image.mpr; refine ⟨(P.symm z).2,mem_univ _,?_⟩; simp
      exact disjoint_left.mp (h _ bad) hr hz
  have eq := congrArg card maps
  simp only [card_map,card_product,U,card_univ] at eq
  exact Nat.eq_of_mul_eq_mul_right hD eq.symm

variable [Fintype X] [LinearOrder X]

private def outside (S : Finset X) : Finset X := univ \ S
private def sharing (P : (X × K) ≃ (Y × K)) (S : Finset X) :=
  (outside S).filter fun x ↦ ¬Disjoint (row P x) (neighborhood P S)

/-- **Add one row, preferring a shared target.** Given ordered finite left vertices and
finite ports, add the least unused vertex sharing a target with the current neighborhood.
If none shares, add the least unused vertex. If all are used, keep the set unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3, p. 122, suggests a tree comparison. This alternative finite growth rule is
defined here. -/
def step (P : (X × K) ≃ (Y × K)) (S : Finset X) : Finset X :=
  let unused := univ \ S
  let shared := unused.filter fun x ↦ ¬Disjoint (row P x) (neighborhood P S)
  if h : shared.Nonempty then insert (shared.min' h) S
  else if h' : unused.Nonempty then insert (unused.min' h') S else S

private lemma extend (P : (X × K) ≃ (Y × K)) (S : Finset X) (hne : S.card < Fintype.card X)
    (hD : 2 ≤ Fintype.card K) (h : (neighborhood P S).card + S.card ≤ Fintype.card K * S.card + 1) :
    S ⊆ step P S ∧ (step P S).card = S.card + 1 ∧
      (neighborhood P (step P S)).card + (S.card + 1) ≤ Fintype.card K * (S.card + 1) + 1 := by
  have common (x : X) (hx : x ∈ outside S) : x ∉ S := (mem_sdiff.mp hx).2
  have grow (x : X) : neighborhood P (insert x S) = row P x ∪ neighborhood P S := by
    simp [neighborhood]
  simp only [step]; split_ifs with h₁ h₂
  · let x := (sharing P S).min' h₁
    have hx := mem_filter.mp ((sharing P S).min'_mem h₁)
    have hi : (row P x ∩ neighborhood P S).Nonempty := not_disjoint_iff_nonempty_inter.mp hx.2
    have eq := card_union_add_card_inter (row P x) (neighborhood P S)
    have hr := row_le P x; have hc := card_pos.mpr hi
    refine ⟨subset_insert ..,card_insert_of_notMem (common _ hx.1),?_⟩
    rw [grow,Nat.mul_succ]; change (row P x ∪ _).card + _ ≤ _; omega
  · let x := (outside S).min' h₂
    have hx := common _ ((outside S).min'_mem h₂)
    have closed : (neighborhood P S).card = S.card := by
      apply closed_card P S (by omega); intro u hu
      by_contra hd; exact h₁ ⟨u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hu⟩,hd⟩⟩
    have cap := card_union_le (row P x) (neighborhood P S)
    have hs := Nat.mul_le_mul_right S.card hD; have hr := row_le P x
    refine ⟨subset_insert ..,card_insert_of_notMem hx,?_⟩
    rw [grow,Nat.mul_succ]; change (row P x ∪ _).card + _ ≤ _; omega
  · exfalso
    have sub : (univ : Finset X) ⊆ S := by
      intro x _; by_contra h; exact h₂ ⟨x,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
    have le := card_le_card sub; rw [card_univ] at le; omega

/-- **Nested witnesses for every size.** Starting with the empty set on a finite ordered
left vertex type, repeat the shared-target rule. The same sequence supplies sets for all
sizes, not a separate existential choice for each threshold.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3(3), p. 122, asks for an asymptotic expansion ceiling. This deterministic
witness is constructed here. -/
def chain (P : (X × K) ≃ (Y × K)) : ℕ → Finset X
  | 0 => ∅
  | k+1 => step P (chain P k)

/-- **Direct finite bound without an infinite tree.** In a bipartite port bijection with
finite ordered left side of size $N$ and finite port set of size $D\ge2$, every prefix of
length $k\le N$ has exactly $k$ vertices and at most $(D-1)k+1$ distinct neighbors. This
remains true with parallel edges and disconnected components. In particular an expansion
factor valid at size $k>0$ cannot exceed $D-1+1/k$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3(1)–(3), p. 122, asks for a comparison with the regular tree and an asymptotic
bound for directed graphs. The sharper finite bound for these port bijections is proved directly
here. -/
theorem profile (P : (X × K) ≃ (Y × K)) (hD : 2 ≤ Fintype.card K) (k : ℕ)
    (hk : k ≤ Fintype.card X) : (chain P k).card = k ∧
    (neighborhood P (chain P k)).card ≤ (Fintype.card K - 1) * k + 1 := by
  have aux (s : ℕ) (hs : s ≤ Fintype.card X) : (chain P s).card = s ∧
      (neighborhood P (chain P s)).card + s ≤ Fintype.card K * s + 1 := by
    induction s with
    | zero => simp [chain,neighborhood]
    | succ s ih =>
      obtain ⟨eq,h⟩ := ih (by omega)
      obtain ⟨_,card,cap⟩ := extend P (chain P s) (by omega) hD (by rwa [eq])
      simp only [chain]; rw [eq] at card cap; exact ⟨card,cap⟩
  obtain ⟨eq,h⟩ := aux k hk
  have mul := Nat.add_mul (Fintype.card K - 1) 1 k
  have d : Fintype.card K - 1 + 1 = Fintype.card K := by omega
  rw [d,one_mul] at mul; exact ⟨eq,by omega⟩


/-- **Real expansion factor at a single size.** In the finite ordered-left port model with
$D\ge2$, suppose every $k$-element left set has at least $a k$ neighbors, where
$1\le k\le |X|$. Then $a\le D-1+1/k$. In particular any fixed positive fraction of a
growing left side forces the additive excess over $D-1$ to tend to zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3(3), p. 122, asks for a vanishing additive term. The exact bound from the nested
finite witness is derived here. -/
theorem ceiling (P : (X × K) ≃ (Y × K)) (hD : 2 ≤ Fintype.card K) (k : ℕ) (h0 : 0 < k)
    (hk : k ≤ Fintype.card X) (a : ℝ)
    (expands : ∀ S : Finset X, S.card = k → a * k ≤ (neighborhood P S).card) :
    a ≤ (Fintype.card K : ℝ) - 1 + 1 / k := by
  obtain ⟨hc,hu⟩ := profile P hD k hk
  have low := expands _ hc
  have bound : ((neighborhood P (chain P k)).card : ℝ) ≤ ((Fintype.card K : ℝ)-1)*k+1 := by
    have hcast : ((Fintype.card K - 1 : ℕ) : ℝ) = (Fintype.card K : ℝ) - 1 :=
      by rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card K),Nat.cast_one]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hcast] using (Nat.cast_le (α := ℝ)).mpr hu
  have pos : (0 : ℝ) < k := by exact_mod_cast h0
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [add_mul, div_mul_cancel₀ _ pos.ne']; exact low.trans bound

/-- **Degree-two cycle with a holding port.** On $\mathbb Z/n\mathbb Z$, one label stays in
place while the other advances by one residue. Retaining the label makes this a bijection
on vertex-port pairs, including when the endpoints of the two labels coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3, p. 122, motivates the comparison at finite size. This cyclic example is
specified here. -/
def cyclic (n : ℕ) : (ZMod n × Bool) ≃ (ZMod n × Bool) where
  toFun z := (if z.2 then z.1 + 1 else z.1,z.2)
  invFun z := (if z.2 then z.1 - 1 else z.1,z.2)
  left_inv := by rintro ⟨x,b⟩; cases b <;> simp
  right_inv := by rintro ⟨x,b⟩; cases b <;> simp

/-- **Sharpness on cyclic degree-two graphs.** For $n>0$ and any nonempty proper set of
residues modulo $n$, the cyclic neighborhood contains strictly more elements than the set.
Hence the additive one in the finite upper bound cannot be uniformly deleted even when
the graph is connected and the degree equals two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3, p. 122, asks about regular-tree obstructions. The tight degree-two example at
every proper positive size is proved here. -/
theorem cyclic_lower (n : ℕ) [NeZero n] (S : Finset (ZMod n)) (hS : S.Nonempty)
    (hs : S ≠ univ) : S.card < (neighborhood (cyclic n) S).card := by
  have inc (x : ZMod n) (h : x ∈ S) (b : Bool) :
      (if b then x + 1 else x) ∈ neighborhood (cyclic n) S :=
    mem_biUnion.mpr ⟨x,h,mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩
  have sub : S ⊆ neighborhood (cyclic n) S := fun x hx ↦ inc x hx false
  by_contra! h
  have eq := eq_of_subset_of_card_le sub h
  obtain ⟨x,hx⟩ := hS
  have all (t : ℕ) : x + (t : ZMod n) ∈ S := by
    induction t with
    | zero => simpa using hx
    | succ t ih =>
      have hh := inc _ ih true
      rw [← eq] at hh; simpa [Nat.cast_succ, add_assoc] using hh
  apply hs; apply eq_univ_of_forall; intro y
  simpa [ZMod.natCast_zmod_val] using all (y-x).val


/-- **Earlier witnesses lie inside later ones.** For ordered finite left vertices and a
finite port set, the growth sequence is monotone even after it has exhausted all vertices.
No lower bound on the degree is needed for this containment property.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3, p. 122, asks for expansion obstructions. The nesting of this deterministic
finite witness sequence is proved here. -/
theorem nested (P : (X × K) ≃ (Y × K)) : Monotone (chain P) := by
  apply monotone_nat_of_le_succ; intro k
  simp only [chain,step]; split_ifs <;> first | exact subset_insert .. | rfl

/-- **The degree-one boundary.** A single port carrying a vertex bijection produces exactly
one distinct target per chosen left vertex: every finite set has neighborhood of the same
cardinality. This explains the degree restriction in the finite ceiling when sets can have
more than one element. No finiteness assumption is needed on the ambient vertex types.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.3, p. 122, motivates the degree dependence. The behavior for this single-port
graph is checked separately here. -/
theorem single_port {A B : Type*} [DecidableEq B] (e : A ≃ B) (S : Finset A) :
    (neighborhood (e.prodCongr (Equiv.refl Unit)) S).card = S.card := by
  have eq : neighborhood (e.prodCongr (Equiv.refl Unit)) S = S.map e.toEmbedding := by
    ext b; simpa [neighborhood,row] using (show (∃ a ∈ S, b = e a) ↔ e.symm b ∈ S from by
      constructor
      · rintro ⟨a,ha,rfl⟩; simpa using ha
      · intro h; exact ⟨_,h,(e.apply_symm_apply _).symm⟩)
  rw [eq,card_map]

end Combinatorics.SmallSetExpansionCeiling
