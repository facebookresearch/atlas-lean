/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.GoodmanTriangleBound
public import MathlibExt.InformationTheory.HammingBall
public import MathlibExt.InformationTheory.MethodOfTypes

/-!
# Triangles in the binary Hamming distance graph

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(1)–(2), pp. 90–91.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.HammingGraphTriangles

open Finset MathlibExt.Combinatorics.SimpleGraph.GoodmanTriangleBound

private abbrev Word (n : ℕ) := Fin n → Bool

/-- **Degree bound on triangles.**
In any finite simple graph $G$ on $N$ vertices where every degree is at most $D$, there are
at most $ND^2$ ordered triangles and at most $\lfloor ND^2/6\rfloor$ three-vertex cliques.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(1), p. 91, asks for an $O(N\Delta^2)$ upper
bound on unordered triangles. The ordered count and the explicit division by six for unordered
cliques are proved here. -/
theorem degree_bound {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hD : ∀ u, G.degree u ≤ D) :
    (orderedTriangles G).card ≤ Fintype.card V * D ^ 2 ∧
      (G.cliqueFinset 3).card ≤ (Fintype.card V * D ^ 2) / 6 := by
  have h : (orderedTriangles G).card ≤ Fintype.card V * D ^ 2 := calc
    _ = _ := card_orderedTriangles G
    _ ≤ ∑ _u : V, D ^ 2 := by
      refine sum_le_sum fun u _ ↦ ?_
      calc
        _ ≤ ∑ _v ∈ G.neighborFinset u, D := sum_le_sum fun v _ ↦
          (card_le_card inter_subset_left).trans ((G.card_neighborFinset_eq_degree u) ▸ hD u)
        _ ≤ _ := by simpa [sq] using Nat.mul_le_mul_right D (hD u)
    _ = _ := by simp
  refine ⟨h, ?_⟩
  rw [card_orderedTriangles_eq_six_mul] at h
  omega

/-- **Binary Hamming graph with a strict threshold.**
The vertices are the length-$n$ binary words. Distinct words form an edge exactly when their
Hamming distance is strictly less than $d$. Thus threshold $d=r+1$ permits distance at most $r$
but never includes a loop.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercises 4.9–4.10, pp. 90–91 (graph convention). -/
def graph (n d : ℕ) : _root_.SimpleGraph (Fin n → Bool) where
  Adj u v := u ≠ v ∧ hammingDist u v < d
  symm := ⟨fun u v h ↦ ⟨h.1.symm, (hammingDist_comm u v) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance (n d : ℕ) : DecidableRel (graph n d).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ hammingDist u v < d))

/-- **Union of the two mismatch supports.**
For binary words $u,v,w$ of length $n$, take the indices where at least one of $v,w$ differs
from $u$. These are precisely the coordinates that are not constant across all three words.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(2), pp. 90–91 (exceptional coordinates). -/
def exceptions {n : ℕ} (u v w : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i ↦ u i ≠ v i ∨ u i ≠ w i

/-- **Twice the exceptional size is the distance sum.**
For any three binary words of length $n$, twice the size of the union of the two mismatch
supports relative to $u$ equals the sum of all three pairwise Hamming distances.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(2), p. 91, hints at bounding the exceptional
coordinates. Here their number is identified exactly as half the sum of the three binary
Hamming distances. -/
theorem twice_exceptions {n : ℕ} (u v w : Fin n → Bool) :
    2 * (exceptions u v w).card = hammingDist u v + hammingDist v w + hammingDist u w := by
  simp only [exceptions, hammingDist, card_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases u i <;> cases v i <;> cases w i <;> decide

private def zip {n : ℕ} : (Word n × Word n) ≃ (Fin n → Bool × Bool) where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Exact count of pairs with bounded exceptional support.**
Fix a binary word $u$ of length $n$ and a budget $s$. The ordered pairs $(v,w)$ with at most $s$
exceptional coordinates number $\sum_{j=0}^s\binom nj3^j$. Coincident words are allowed in this
count. At each exception there are three possible ordered bit pairs other than $(u_i,u_i)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(2), p. 91, asks for an upper bound on
triangles. Here the sum of binomial terms counts a larger envelope of ordered pairs exactly; it
includes coincident words and is not itself the triangle count. -/
theorem anchored_count {n : ℕ} (u : Fin n → Bool) (s : ℕ) :
    #{p : (Fin n → Bool) × (Fin n → Bool) | (exceptions u p.1 p.2).card ≤ s} =
      ∑ j ∈ range (s + 1), n.choose j * 3 ^ j := by
  let base (i : Fin n) := (u i, u i)
  calc
    _ = (Hamming.ball base s).card := by
      apply card_equiv zip
      intro p
      simp only [mem_filter, mem_univ, true_and, Hamming.mem_ball]
      have he : exceptions u p.1 p.2 = univ.filter (fun i ↦ base i ≠ zip p i) := by
        ext i
        simp [exceptions, base, zip, Prod.ext_iff]
        tauto
      rw [he]; rfl
    _ = _ := by simp [Hamming.card_ball]

private lemma anchored_le {n r : ℕ} (u : Word n) :
    let G := graph n (r + 1)
    #{p : Word n × Word n | G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj u p.2} ≤
      ∑ j ∈ range (3 * r / 2 + 1), n.choose j * 3 ^ j := by
  rw [← anchored_count u]
  apply card_le_card
  intro p hp
  obtain ⟨huv, hvw, huw⟩ := (mem_filter.mp hp).2
  have h := twice_exceptions u p.1 p.2
  exact mem_filter.mpr ⟨mem_univ _, by have := huv.2; have := hvw.2; have := huw.2; omega⟩

/-- **Triangle counts for the binary Hamming graph.**
At strict threshold $d=r+1$, all three distances in a triangle are at most $r$, so at most
$\lfloor3r/2\rfloor$ coordinates are exceptional. The number of ordered triangles is at most
$B=2^n\sum_{j=0}^{\lfloor3r/2\rfloor}\binom nj3^j$, and the number of unordered triangles
(three-element cliques of distinct words) is at most $\lfloor B/6\rfloor$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(2), pp. 90–91, asks for the binary bound summed
through $3d/2$. Here strict threshold $d=r+1$ gives cutoff $\lfloor3r/2\rfloor$ for ordered
triples and division by six for unordered triangles; no improved GV bound is asserted. -/
theorem triangle_bound (n r : ℕ) :
    let G := graph n (r + 1)
    let B := 2 ^ n * ∑ j ∈ range (3 * r / 2 + 1), n.choose j * 3 ^ j
    (orderedTriangles G).card ≤ B ∧ (G.cliqueFinset 3).card ≤ B / 6 := by
  intro G B
  have h : (orderedTriangles G).card ≤ B := calc
    _ = ∑ u, #{p : Word n × Word n | G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj u p.2} := by
      simp only [orderedTriangles, card_filter]
      rw [← univ_product_univ, sum_product]
    _ ≤ ∑ _u : Word n, ∑ j ∈ range (3 * r / 2 + 1), n.choose j * 3 ^ j :=
      sum_le_sum fun u _ ↦ anchored_le u
    _ = _ := by simp [B, Word]
  refine ⟨h, ?_⟩
  rw [card_orderedTriangles_eq_six_mul] at h; omega

open MathlibExt.InformationTheory.MethodOfTypes

private def relative {n : ℕ} (u : Word n) : (Word n × Word n) ≃ (Fin n → Bool × Bool) where
  toFun p i := (u i ^^ p.1 i, u i ^^ p.2 i)
  invFun z := (fun i ↦ u i ^^ (z i).1, fun i ↦ u i ^^ (z i).2)
  left_inv p := by apply Prod.ext <;> funext i <;> simp
  right_inv z := by funext i; simp

/-- **Triangle mismatch patterns.**
For three words $u,v,w$ of length $n$, record at each position the pair of bits indicating
whether $v$ and $w$ differ from $u$. A type is a multiset of $n$ such pairs. Retain those for
which the counts of first bits set, unequal bits, and second bits set all lie strictly between
zero and $d$. These are precisely the admissible types at strict graph threshold $d$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(2), pp. 90–91 (finite type refinement). -/
def triangleTypes (n d : ℕ) : Finset (Sym (Bool × Bool) n) := univ.filter fun s ↦
  (s : Multiset (Bool × Bool)).countP (fun a ↦ a.1 = true) ∈ Set.Ioo 0 d ∧
  (s : Multiset (Bool × Bool)).countP (fun a ↦ a.1 ≠ a.2) ∈ Set.Ioo 0 d ∧
  (s : Multiset (Bool × Bool)).countP (fun a ↦ a.2 = true) ∈ Set.Ioo 0 d

private lemma countP_seq {n : ℕ} (z : Fin n → Bool × Bool) (p : Bool × Bool → Prop)
    [DecidablePred p] : (seqType z : Multiset (Bool × Bool)).countP p = #{i | p (z i)} := by
  simp only [seqType, Sym.coe_mk, Multiset.countP_map, ← filter_val, card_val]

private lemma type_iff {n d : ℕ} (u : Word n) (p : Word n × Word n) :
    let G := graph n d
    G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj u p.2 ↔ seqType (relative u p) ∈ triangleTypes n d := by
  have h₁ i : (relative u p i).1 = true ↔ u i ≠ p.1 i := by
    change (u i ^^ p.1 i) = true ↔ _; cases u i <;> cases p.1 i <;> decide
  have h₂ i : (relative u p i).1 ≠ (relative u p i).2 ↔ p.1 i ≠ p.2 i := by
    change (u i ^^ p.1 i) ≠ (u i ^^ p.2 i) ↔ _; cases u i <;> cases p.1 i <;> cases p.2 i <;> decide
  have h₃ i : (relative u p i).2 = true ↔ u i ≠ p.2 i := by
    change (u i ^^ p.2 i) = true ↔ _; cases u i <;> cases p.2 i <;> decide
  simp only [triangleTypes, mem_filter, mem_univ, true_and, countP_seq, h₁, h₂, h₃, Set.mem_Ioo]
  change (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ↔
    (0 < hammingDist u p.1 ∧ _) ∧ (0 < hammingDist p.1 p.2 ∧ _) ∧ (0 < hammingDist u p.2 ∧ _)
  simp only [hammingDist_pos]
  rfl

/-- **Exact multinomial triangle count.**
For the length-$n$ binary graph at strict distance threshold $d$, sum over admissible mismatch
types. If $c_a$ is the count of bit pair $a$ in a type, then that type contributes
$n!/\prod_a c_a!$ ordered pairs per anchor. Multiplying the sum by $2^n$ counts all ordered
triangles, with the three positive-distance tests excluding coincidences.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(2), pp. 90–91 (exact type-count refinement).
-/
theorem exact_count (n d : ℕ) : (orderedTriangles (graph n d)).card =
    2 ^ n * ∑ s ∈ triangleTypes n d, n.factorial /
      ∏ a, ((s : Multiset (Bool × Bool)).count a).factorial := by
  let G := graph n d
  let T := triangleTypes n d
  have h (u : Word n) : #{p : Word n × Word n | G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj u p.2} =
      ∑ s ∈ T, n.factorial / ∏ a, ((s : Multiset (Bool × Bool)).count a).factorial := calc
    _ = #{z | seqType z ∈ T} := by
      apply card_equiv (relative u); intro p
      simpa only [mem_filter, mem_univ, true_and] using type_iff (d := d) u p
    _ = ∑ s ∈ T, (typeClass s).card := (sum_card_fiberwise_eq_card_filter univ T seqType).symm
    _ = _ := by
      apply sum_congr rfl; intro s _
      apply Nat.eq_div_of_mul_eq_left (by positivity)
      exact card_typeClass_mul_prod_factorial s
  calc
    _ = ∑ u, #{p : Word n × Word n | G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj u p.2} := by
      simp only [orderedTriangles, card_filter]; rw [← univ_product_univ, sum_product]
    _ = _ := by simp [h, Word, T]

end MathlibExt.Combinatorics.Coding.HammingGraphTriangles
