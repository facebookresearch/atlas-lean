/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA

/-! # One marked square word separates two kinds of pumping -/

@[expose] public section

namespace CopyPump

/-- **A unary block with a trailing marker.**
The block of index $p$ consists of $p$ false bits followed by one true bit. Concatenating two
such blocks with the same index gives the marked square used to test pumping decompositions.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.9.1, third example, p. 71 and §3.8.2, second example, p. 130, use two copies
of this block, with $0,1$ or $a,b$ as letters. -/
def block (p : ℕ) : List Bool := List.replicate p false ++ [true]

/-- **Two marked unary blocks form a square exactly at equal lengths.**
A word made by concatenating blocks of indices $p$ and $q$ is two identical words precisely
when $p=q$. The root must end at a marker and contain just one marker; no separate delimiter
outside the binary alphabet is assumed.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.9.1, third example, p. 71, uses the mismatch between the two runs after
pumping one side. Here the underlying test for a square is proved for both block lengths. -/
theorem marked_square (p q : ℕ) : (∃ t, block p ++ block q = t ++ t) ↔ p = q := by
  constructor
  · rintro ⟨t,he⟩
    have cnt := congrArg (List.count true) he
    have ct (k : ℕ) : (block k).count true = 1 := by simp [block,List.count_eq_zero_of_not_mem]
    simp only [List.count_append,ct] at cnt
    have hc : t.count true = 1 := by omega
    cases t using List.reverseRecOn with
    | nil => simp at hc
    | append_singleton t b _ =>
      have hl := congrArg List.getLast? he
      have hb : b = true := by
        simp only [block,← List.append_assoc,List.getLast?_concat] at hl
        exact Option.some.inj hl.symm
      subst b
      have hz : true ∉ t := List.count_eq_zero.mp (by simpa using hc)
      have hall : t = List.replicate t.length false := List.eq_replicate_of_mem (by
        intro b hb; cases b <;> first | rfl | exact (hz hb).elim)
      let k := t.length
      have ht : t ++ [true] = block k := congrArg (· ++ [true]) hall
      rw [ht] at he
      have idx (i j : ℕ) : (block i ++ block j).idxOf true = i := by
        rw [List.idxOf_append_of_mem (show true ∈ block i by simp [block])]
        simp [block,List.idxOf_append_of_notMem]
      have hidx := congrArg (List.idxOf true) he
      simp only [idx] at hidx
      have hlen := congrArg List.length he
      simp [block] at hlen
      omega
  · rintro rfl; exact ⟨_,rfl⟩

/-- **Doubling any legal early nonempty factor destroys the marked square.**
Split the two identical blocks of index $p$ as $xyz$, with $y$ nonempty and $xy$ of length
at most $p$. Duplicating $y$ yields the blocks with indices $p+|y|$ and $p$, so the result
cannot be a square. In particular the binary copy language is not regular.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.9.1, third example, p. 71, uses this marked witness in the regular pumping
lemma. The statement also identifies the exact duplicated word rather than only rejecting it. -/
theorem early_pump :
    (∀ (p : ℕ) (x y z : List Bool), block p ++ block p = x++y++z →
      x.length + y.length ≤ p → y ≠ [] →
      x++y++y++z = block (p+y.length) ++ block p ∧ ¬∃ t, x++y++y++z = t++t) ∧
    ¬Language.IsRegular ({w | ∃ t : List Bool, w = t++t} : Language Bool) := by
  have cut (p : ℕ) (x y z : List Bool) (h : block p ++ block p = x++y++z)
      (hp : x.length+y.length ≤ p) (hy : y ≠ []) :
      x++y++y++z = block (p+y.length) ++ block p ∧ ¬∃ t, x++y++y++z = t++t := by
    have hcut := congrArg (List.take (x.length+y.length)) h
    have hab : x ++ y = List.replicate (x.length+y.length) false := by
      simpa [block,List.append_assoc,List.take_append,List.take_replicate,
        Nat.min_eq_left hp,Nat.sub_eq_zero_of_le hp,
        List.take_of_length_le (Nat.le_add_right _ _)] using hcut.symm
    have pred (b : Bool) (hb : b ∈ x++y) : b = false :=
      List.eq_of_mem_replicate (hab ▸ hb)
    have hx' := List.eq_replicate_of_mem (fun b (hb : b ∈ x) => pred b (List.mem_append_left _ hb))
    have hy' := List.eq_replicate_of_mem (fun b (hb : b ∈ y) => pred b (List.mem_append_right _ hb))
    have comm : x++y = y++x := by
      calc x++y = List.replicate (x.length+y.length) false := hab
           _ = _ := by rw [Nat.add_comm,List.replicate_add,← hy',← hx']
    have eq : x++y++y++z = block (p+y.length) ++ block p := by
      calc x++y++y++z = y++(x++y++z) := by
               simpa only [List.append_assoc] using congrArg (· ++ (y++z)) comm
           _ = y++(block p ++ block p) := by rw [h]
           _ = _ := by
             conv_lhs => rw [hy']
             simp only [block,Nat.add_comm p,List.replicate_add,List.append_assoc]
    refine ⟨eq,?_⟩
    rw [eq,marked_square]; have := List.length_pos_iff.mpr hy; omega
  refine ⟨cut,?_⟩
  rintro ⟨σ,hσ,D,hD⟩
  let p := Fintype.card σ
  have acc : block p ++ block p ∈ D.accepts := hD ▸ (show ∃ t, _ = t++t from ⟨block p,rfl⟩)
  obtain ⟨x,y,z,he,hlen,hy,hAll⟩ := D.pumping_lemma acc (by simp [block,p])
  have twice : y++y ∈ KStar.kstar ({y} : Language Bool) :=
    Language.mem_kstar.mpr ⟨[y,y],by simp,fun u hu => by
      change u = y
      simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using hu⟩
  have mem := hAll (Language.mem_mul.mpr ⟨_,Language.mem_mul.mpr ⟨x,rfl,_,twice,rfl⟩,z,rfl,rfl⟩)
  rw [hD] at mem
  change ∃ t, _ = t++t at mem
  exact (cut p x y z he hlen hy).2 (by simpa only [List.append_assoc] using mem)

/-- **A legal synchronized two-factor pump on the very same square.**
For $p\ge3$, choose the zero immediately before the first marker and the zero immediately after
it as the two pumped substrings. Their combined length is positive and their span is three.
Every common exponent $i$, including zero, produces the square of the block of index $p-1+i$.
Subtraction of natural lengths is truncated. This is a witness that this word does not refute
the context-free pumping condition, not a claim that the copy language is context-free.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.8.2, second example, p. 130, displays this simultaneous decomposition and
contrasts it with the separated four-run witness. The explicit root at every exponent is derived
here. -/
theorem paired_pump (p : ℕ) (hp : 3 ≤ p) :
    ∃ u v x y z : List Bool, block p ++ block p = u++v++x++y++z ∧
      0 < (v++y).length ∧ (v++x++y).length ≤ p ∧
      ∀ i : ℕ, u ++ (List.replicate i v).flatten ++ x ++ (List.replicate i y).flatten ++ z =
        block (p-1+i) ++ block (p-1+i) := by
  refine ⟨List.replicate (p-1) false,[false],[true],[false],block (p-1),?_,by decide,?_,?_⟩
  · have h := List.replicate_succ' (n := p-1) (a := false)
    have h' := List.replicate_succ (n := p-1) (a := false)
    rw [show p-1+1=p by omega] at h h'
    simp only [block,List.append_assoc,List.cons_append,List.nil_append]
    conv_lhs => lhs; rw [h]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [h']; rfl
  · exact hp
  · intro i
    have flat : (List.replicate i [false]).flatten = List.replicate i false := by simp
    rw [flat]
    simp only [block,List.append_assoc,List.cons_append,List.nil_append]
    rw [List.replicate_add]
    simp only [List.append_assoc]
    congr 3
    rw [← List.append_assoc,List.replicate_append_replicate,Nat.add_comm i]
    rw [List.replicate_add,List.append_assoc]

end CopyPump
