/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PolarTransform

/-!
# Reversible histories across a polar sibling merge

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(5)–(6), second equalities, and Lemma
16.5.8, pp. 329–330.
-/

public section

namespace InformationTheory.PolarSibling

open PolarTransform

/-- **Completed sibling rows as a flat polar prefix.**
For any row count $k$, take the two input histories of length $k$. Transform each aligned pair
$(u,v)$ to $(u\mathbin{\mathrm{xor}}v,v)$ and interleave in that order. This equivalence goes
to all binary prefixes of length $2k$; its inverse recovers both histories.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Lemma 16.5.8, p. 330. -/
@[expose] def completedEquiv (k : ℕ) : ((Fin k → Bool) × (Fin k → Bool)) ≃ (Fin (k * 2) → Bool) :=
  (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ Bool) (fun _ ↦ Bool)).symm.trans <|
    (Equiv.piCongrRight (fun _ ↦ polarBits.trans (finTwoArrowEquiv Bool).symm)).trans <|
    (Equiv.curry (Fin k) (Fin 2) Bool).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))

/-- **Completed histories with a current XOR.**
For $k$ completed rows, append one Boolean observation to the $2k$ transformed bits. This is
a bijection from the two original length-$k$ histories and the extra observation to a flat
prefix of length $2k+1$. Immediately before a retained bit, that extra observation is the XOR
of the two current source bits.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(6) and Lemma 16.5.8, pp. 329–330. -/
@[expose] def extendedEquiv (k : ℕ) :
    (((Fin k → Bool) × (Fin k → Bool)) × Bool) ≃ (Fin (k * 2 + 1) → Bool) :=
  ((completedEquiv k).prodCongr (Equiv.refl Bool)).trans <|
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ ↦ Bool))

/-- **Slot values at a sibling merge.**
For two input columns $w$ of length $n$, output slots $2i$ and $2i+1$ contain respectively
the XOR of row $i$ and its second input bit. All row indices here start at zero.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(5)–(6), pp. 329–330 (the sibling
observations). -/
theorem slot_values {n : ℕ} (i : Fin n) (w : (Fin n → Bool) × (Fin n → Bool)) :
    completedEquiv n w (finProdFinEquiv (i, 0)) = (w.1 i ^^ w.2 i) ∧
    completedEquiv n w (finProdFinEquiv (i, 1)) = w.2 i := by
  have h (b : Fin 2) : finProdFinEquiv.symm (finProdFinEquiv (i, b)) = (i, b) :=
    finProdFinEquiv.symm_apply_apply _
  change (finTwoArrowEquiv Bool).symm (polarBits (w.1 (finProdFinEquiv.symm _).1,
    w.2 (finProdFinEquiv.symm _).1)) (finProdFinEquiv.symm _).2 = _ ∧ _
  constructor <;> simp [completedEquiv, Equiv.arrowCongr, h, finTwoArrowEquiv, polarBits]

/-- **Original histories before a sibling row.**
For two input columns of length $n$ and $i<n$, restrict each column to rows strictly earlier
than $i$. Neither value in the current row belongs to this observation.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Lemma 16.5.8, p. 330. -/
@[expose] def oldHistories {n : ℕ} (i : Fin n) (w : (Fin n → Bool) × (Fin n → Bool)) :
    (Fin i.val → Bool) × (Fin i.val → Bool) :=
  (fun a ↦ w.1 (a.castLE i.isLt.le), fun a ↦ w.2 (a.castLE i.isLt.le))

/-- **Actual flat prefixes at both sibling slots.**
Fix a row $i$ of two $n$-bit input columns $w$. With $z$ the output word, the prefix strictly
before the XOR slot is a bijective recoding of both original histories. Before the retained
slot, the prefix is a bijective recoding of those histories together with the current XOR.
The two restrictions of $z$ on the left use its ordinary flat order.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(5)–(6) and Lemma 16.5.8, pp. 329–330.
-/
theorem recode_prefixes {n : ℕ} (i : Fin n) (w : (Fin n → Bool) × (Fin n → Bool)) :
    let z := completedEquiv n w
    (fun a : Fin (i.val * 2) ↦ z (a.castLE (by omega))) = completedEquiv i.val (oldHistories i w) ∧
      (fun a : Fin (i.val * 2 + 1) ↦ z (a.castLE (by omega))) =
        extendedEquiv i.val (oldHistories i w, w.1 i ^^ w.2 i) := by
  intro z
  have hfirst : (fun a : Fin (i.val * 2) ↦ z (a.castLE (by omega))) =
      completedEquiv i.val (oldHistories i w) := rfl
  refine ⟨hfirst, funext fun a ↦ ?_⟩
  refine Fin.lastCases ?_ (fun b ↦ ?_) a
  · change z _ = Fin.snoc (α := fun _ ↦ Bool)
      (completedEquiv i.val (oldHistories i w)) (w.1 i ^^ w.2 i) _
    rw [Fin.snoc_last]
    convert (slot_values i w).1 using 1
    congr 1; apply Fin.ext; simp [finProdFinEquiv]; omega
  · change z (b.castSucc.castLE _) =
      Fin.snoc (α := fun _ ↦ Bool) (completedEquiv i.val (oldHistories i w)) _ b.castSucc
    rw [Fin.snoc_castSucc]; exact congrFun hfirst b

/-- **Joint laws before and after recoding each sibling history.**
For any law $P$ of two $n$-bit input columns and any row $i<n$, observe the flat output prefix
and the next bit. Before the XOR, this joint law is the image of the original histories and
the XOR under a bijection of histories alone. Before the retained bit, the same holds with
the current XOR included in the original observation. In both cases the target is unchanged.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Lemma 16.5.8 and Proposition 16.5.6(5)–(6), pp. 329–330
(pushforward form); the source states them for the variables of the polar transform of
independent, identically distributed Bernoulli bits (§16.5.1, p. 326), not for an arbitrary law
of the two columns. -/
theorem sibling_joint_laws {n : ℕ} (P : PMF ((Fin n → Bool) × (Fin n → Bool))) (i : Fin n) :
    let Z := P.map (completedEquiv n)
    (Z.map fun z ↦ ((fun a : Fin (i.val * 2) ↦ z (a.castLE (by omega))),
        z (finProdFinEquiv (i, 0)))) = (P.map fun w ↦ (oldHistories i w, w.1 i ^^ w.2 i)).map
          ((completedEquiv i.val).prodCongr (Equiv.refl Bool)) ∧
    (Z.map fun z ↦ ((fun a : Fin (i.val * 2 + 1) ↦ z (a.castLE (by omega))),
        z (finProdFinEquiv (i, 1)))) =
        (P.map fun w ↦ ((oldHistories i w, w.1 i ^^ w.2 i), w.2 i)).map
          ((extendedEquiv i.val).prodCongr (Equiv.refl Bool)) := by
  dsimp only
  simp only [PMF.map_comp, Function.comp_def]
  constructor
  · exact congrArg (fun f ↦ P.map f) (funext fun w ↦ Prod.ext (recode_prefixes i w).1
      (slot_values i w).1)
  · exact congrArg (fun f ↦ P.map f) (funext fun w ↦ Prod.ext (recode_prefixes i w).2
      (slot_values i w).2)

private lemma relabel {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (q : PMF (A × C))
    (e : A ≃ B) : finiteConditionalEntropy (q.map (e.prodCongr (Equiv.refl C))) =
      finiteConditionalEntropy q := by
  let E := e.prodCongr (Equiv.refl C)
  have h := shannonEntropy_eq_add_finiteConditionalEntropy (q.map E)
  have hfst : (q.map E).map Prod.fst = (q.map Prod.fst).map e := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [shannonEntropy_map_equiv, hfst, shannonEntropy_map_equiv] at h
  linarith [shannonEntropy_eq_add_finiteConditionalEntropy q]

/-- **Conditional entropies at the XOR and retained slots.**
Let $P$ be any joint law of two length-$n$ binary columns. For row $i<n$, take the actual
flat output prefix and the next output bit. Its conditional entropy in bits equals that for
the source histories and the current XOR target at the first slot. At the second slot the
target is the current second input; the source histories are augmented by the current XOR.
No independence or positivity hypothesis on $P$ is needed for these averaged entropies.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(5)–(6), second equalities, and Lemma
16.5.8, pp. 329–330; the source states them for the variables of the polar transform of
independent, identically distributed Bernoulli bits (§16.5.1, p. 326), not for an arbitrary joint
law of the two columns. -/
theorem sibling_conditional_entropies {n : ℕ} (P : PMF ((Fin n → Bool) × (Fin n → Bool)))
    (i : Fin n) :
    let Z := P.map (completedEquiv n)
    finiteConditionalEntropy (Z.map fun z ↦
        ((fun a : Fin (i.val * 2) ↦ z (a.castLE (by omega))), z (finProdFinEquiv (i, 0)))) =
      finiteConditionalEntropy (P.map fun w ↦ (oldHistories i w, w.1 i ^^ w.2 i)) ∧
    finiteConditionalEntropy (Z.map fun z ↦
        ((fun a : Fin (i.val * 2 + 1) ↦ z (a.castLE (by omega))), z (finProdFinEquiv (i, 1)))) =
      finiteConditionalEntropy (P.map fun w ↦ ((oldHistories i w, w.1 i ^^ w.2 i), w.2 i)) := by
  dsimp only
  obtain ⟨h₀, h₁⟩ := sibling_joint_laws P i
  rw [h₀, h₁, relabel, relabel]
  exact ⟨rfl, rfl⟩

end InformationTheory.PolarSibling
