/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Basic

/-!
# Mann's product criterion for orthogonal Latin squares

This file proves that two finite Latin squares are orthogonal exactly when the
rowwise product of the first square with the inverse of the second is Latin.
Rows are viewed as permutations and composed right-to-left.

The statement follows H. B. Mann, "The construction of orthogonal Latin
squares", *Annals of Mathematical Statistics* 13 (1942), 418–423, as restated
by O. Zaikin, E. Vatutin, and C. Bright in
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Zaikin/zaikin4.tex>, lines 112, 127,
345–349, and 386–389.
-/

@[expose] public section

namespace MetaMathlibExt

/-- For $F : \alpha \to \beta \to \gamma$, the map $\alpha \times \beta \to \gamma \times \beta$,
$(a, b) \mapsto (F(a, b), b)$, which keeps the second coordinate, is a bijection if and only
if, for every $b : \beta$, the map $a \mapsto F(a, b)$ from $\alpha$ to $\gamma$ is a
bijection. -/
private theorem bijective_prod_mk_fst_iff {α β γ : Type*} (F : α → β → γ) :
    Function.Bijective (fun p : α × β => (F p.1 p.2, p.2)) ↔
      ∀ b, Function.Bijective (fun a => F a b) := by
  constructor
  · intro h b
    refine ⟨fun a₁ a₂ ha => ?_, fun c => ?_⟩
    · have hpair : (F a₁ b, b) = (F a₂ b, b) := congrArg (·, b) ha
      exact congrArg Prod.fst (h.1 (a₁ := (a₁, b)) (a₂ := (a₂, b)) hpair)
    · obtain ⟨⟨a, b'⟩, hp⟩ := h.2 (c, b)
      have hp' : (F a b', b') = (c, b) := hp
      obtain rfl : b' = b := congrArg Prod.snd hp'
      exact ⟨a, congrArg Prod.fst hp'⟩
  · intro h
    exact (Equiv.prodCongrLeft fun b => Equiv.ofBijective (fun a => F a b) (h b)).bijective

/-- **Mann's product criterion for orthogonal Latin squares.** Let $n$ be a natural number,
write $[n] = \{0, \dots, n-1\}$, and let $A$ and $B$ be Latin squares of order $n$ with rows,
columns and entries indexed by $[n]$: every row and every column of each square is a bijection
of $[n]$. For a row index $i$ write $A_i$ and $B_i$ for the permutations $j \mapsto A_{ij}$ and
$j \mapsto B_{ij}$ of $[n]$. Then the map $(i, j) \mapsto (A_{ij}, B_{ij})$ is a bijection of
$[n] \times [n]$ (that is, $A$ and $B$ are orthogonal) if and only if the square $C$ with
entries $C_{ij} = A_i(B_i^{-1}(j))$ is a Latin square, meaning that every row $j \mapsto C_{ij}$
and every column $i \mapsto C_{ij}$ of $C$ is a bijection of $[n]$.

The equivalence uses only the row conditions on $A$ and $B$; the column conditions are kept so
that both inputs are Latin squares. The row condition on $C$ follows from the row conditions on
$A$ and $B$, and is included so that the right side is the full Latin-square condition. -/
theorem mann_product_criterion_for_orthogonal_latin_squares
    {n : ℕ} (A B : Fin n → Fin n → Fin n)
    (hArow : ∀ i, Function.Bijective (A i))
    (_hAcol : ∀ j, Function.Bijective (fun i => A i j))
    (hBrow : ∀ i, Function.Bijective (B i))
    (_hBcol : ∀ j, Function.Bijective (fun i => B i j)) :
    Function.Bijective (fun ij : Fin n × Fin n => (A ij.1 ij.2, B ij.1 ij.2)) ↔
      ((∀ i, Function.Bijective
          (fun j => A i ((Equiv.ofBijective (B i) (hBrow i)).symm j))) ∧
        ∀ j, Function.Bijective
          (fun i => A i ((Equiv.ofBijective (B i) (hBrow i)).symm j))) := by
  have hP : ∀ i, Function.Bijective
      (fun j => A i ((Equiv.ofBijective (B i) (hBrow i)).symm j)) := by
    intro i
    exact (hArow i).comp (Equiv.ofBijective (B i) (hBrow i)).symm.bijective
  have hPhi : Function.Bijective
      (fun ij : Fin n × Fin n => (ij.1, B ij.1 ij.2)) :=
    (Equiv.prodComm (Fin n) (Fin n)).bijective.comp
      (((bijective_prod_mk_fst_iff (fun j i => B i j)).2 hBrow).comp
        (Equiv.prodComm (Fin n) (Fin n)).bijective)
  have hEq : (fun ij : Fin n × Fin n => (A ij.1 ij.2, B ij.1 ij.2)) =
      (fun p : Fin n × Fin n =>
        (A p.1 ((Equiv.ofBijective (B p.1) (hBrow p.1)).symm p.2), p.2)) ∘
      (fun ij : Fin n × Fin n => (ij.1, B ij.1 ij.2)) := by
    funext ⟨i, j⟩
    simp
  have hTransfer : Function.Bijective
      (fun ij : Fin n × Fin n => (A ij.1 ij.2, B ij.1 ij.2)) ↔
      Function.Bijective
        (fun p : Fin n × Fin n =>
          (A p.1 ((Equiv.ofBijective (B p.1) (hBrow p.1)).symm p.2), p.2)) := by
    rw [hEq]
    exact Function.Bijective.of_comp_iff _ hPhi
  have hPsi_iff := bijective_prod_mk_fst_iff
    (fun i k => A i ((Equiv.ofBijective (B i) (hBrow i)).symm k))
  constructor
  · intro hF
    exact ⟨hP, hPsi_iff.mp (hTransfer.mp hF)⟩
  · intro h
    exact hTransfer.mpr (hPsi_iff.mpr h.2)

end MetaMathlibExt
