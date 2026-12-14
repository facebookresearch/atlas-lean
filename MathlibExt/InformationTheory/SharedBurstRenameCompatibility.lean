/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace InformationTheory

private def whereLabel (k s i : ℕ) := (i < s ∨ s+k ≤ i) ∧ i < 2*k+1
private def dupWord (k : ℕ) (S : Finset ℕ) (i : ℕ) :=
  if k < i ∧ i-k∈S then i-(k+1) else i

private theorem rename_at (k s : ℕ) (h : 1 ≤ s ∧ s ≤ k) (S : Finset ℕ)
    (sub : ∀ t ∈ S, 1 ≤ t ∧ t ≤ k) :
    (∀ i j,whereLabel k s i → whereLabel k s j → (dupWord k S i=dupWord k S j ↔ i=j)) ↔ s∉S := by
  constructor
  · intro ok mem
    have same : dupWord k S (s-1)=dupWord k S (s+k) := by
      simp [dupWord,show ¬k < s-1 by omega,show k < s+k by omega,mem]; omega
    have e := (ok (s-1) (s+k) (by dsimp [whereLabel]; omega) (by dsimp [whereLabel]; omega)).mp same
    omega
  · intro absent i j hi hj; refine ⟨?_,fun eq => congrArg _ eq⟩; intro eq
    dsimp [whereLabel] at hi hj; dsimp [dupWord] at eq
    have cut {u v : ℕ} (live : k < u ∧ u-k∈S) (ident : u-(k+1)=v)
        (hu : (u < s ∨ s+k≤u) ∧ u < 2*k+1) (hv : (v < s ∨ s+k≤v) ∧ v < 2*k+1) : False := by
      have room := sub _ live.2; have es : u-k=s := by omega
      exact absent (es ▸ live.2)
    split_ifs at eq with left right right
    · omega
    · exact (cut left eq hi hj).elim
    · exact (cut right eq.symm hj hi).elim
    · exact eq

/-- **A common anonymized burst can realize any finite compatibility table.**
An archive has $2k+1$ positions numbered from zero, with $k>0$. All sensors lose the same $k$
consecutive positions, starting at one unknown integer $s$ between one and $k$, inclusive.
Outside that window each sensor is checked against one fixed reference only by equality of
labels across retained positions: the names themselves are private to the sensor. Prescribe
any subset of the allowed starts for each sensor to reject. There are records realizing exactly
that table simultaneously, with all reference labels distinct and each sensor label occurring
at most twice. In particular a family of $k$ records can reject every common start while every
proper subfamily still has a common start. The obstruction need not involve frequent labels.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §23.3.1, Remark 23.2(1), p. 451, for ambiguity of observations.
Proved here: simultaneous feasible offsets under one contiguous loss and private names.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shared_burst_rename_compatibility {J : Type*} (k : ℕ) (live : 0 < k)
    (forbid : J → Finset ℕ) (bounds : ∀ j t, t ∈ forbid j → 1 ≤ t ∧ t ≤ k) :
    let ok := fun (w : ℕ → ℕ) s => ∀ i < 2*k+1,∀ j < 2*k+1,(i < s ∨ s+k ≤ i) → (j < s ∨ s+k ≤ j) →
      (w i=w j ↔ i=j)
    let twice := fun (w : ℕ → ℕ) => ∀ i j l : ℕ,w i=w j → w j=w l → i=j ∨ j=l ∨ i=l
    (∃ recs : J → ℕ → ℕ,(∀ j,twice (recs j)) ∧
      ∀ j s,1≤s → s≤k → (ok (recs j) s ↔ s∉forbid j)) ∧
    (∃ recs : Fin k → ℕ → ℕ,(∀ j,twice (recs j)) ∧
      (¬∃ s,1≤s ∧ s≤k ∧ ∀ j,ok (recs j) s) ∧
      ∀ gone : Fin k,∃ s,1≤s ∧ s≤k ∧ ∀ j,j≠gone → ok (recs j) s) := by
  let ok := fun (w : ℕ → ℕ) s => ∀ i < 2*k+1,∀ j < 2*k+1,(i < s ∨ s+k ≤ i) → (j < s ∨ s+k ≤ j) →
    (w i=w j ↔ i=j)
  have two (S : Finset ℕ) (i j l : ℕ) (e : dupWord k S i=dupWord k S j)
      (f : dupWord k S j=dupWord k S l) : i=j ∨ j=l ∨ i=l := by
    dsimp [dupWord] at e f; split_ifs at * <;> omega
  have pass (S : Finset ℕ) (sub : ∀ t∈S,1≤t ∧ t≤k) (s : ℕ) (p : 1≤s) (q : s≤k) :
      ok (dupWord k S) s ↔ s∉S := by
    rw [← rename_at k s ⟨p,q⟩ S sub]; constructor
    · intro h i j hi hj; exact h i hi.2 j hj.2 hi.1 hj.1
    · intro h i hi j hj u v; exact h i j ⟨u,hi⟩ ⟨v,hj⟩
  let word := fun j : Fin k => dupWord k {j.val+1}
  have idx (j : Fin k) (s : ℕ) (p : 1≤s) (q : s≤k) : ok (word j) s ↔ s≠j.val+1 := by
    have sub : ∀ t∈({j.val+1} : Finset ℕ),1≤t ∧ t≤k := by
      intro t ht; rcases Finset.mem_singleton.mp ht with rfl; have := j.isLt; omega
    simpa [word] using pass {j.val+1} sub s p q
  refine ⟨⟨fun j => dupWord k (forbid j),fun j => two _,fun j s => pass _ (bounds j) s⟩,
    word,fun _ => two _,?_,?_⟩
  · rintro ⟨s,p,q,h⟩; let j : Fin k := ⟨s-1,by omega⟩; have ne := (idx j s p q).mp (h j)
    dsimp [j] at ne; omega
  · intro j; have n := j.isLt; refine ⟨j.val+1,by omega,by omega,?_⟩
    intro l ne; apply (idx l _ (by omega) (by omega)).mpr; intro eq; apply ne; apply Fin.ext; omega

end InformationTheory
