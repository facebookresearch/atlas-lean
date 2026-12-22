/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Shared block clauses give a three-layer circuit for rectangular parity.**
On $d$ blocks of $w$ bits, a bottom disjunction rejects one particular block pattern. A
middle conjunction enforces one prescribed word of block parities; the output disjunction
uses exactly the positive-parity words. With positive block count and width, the three
layer sizes are $d2^w,2^{d-1},1$. Bottom gates are shared across all middle gates.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 4.12(a),(c), p. 108. Part (c) asks for a depth-3 circuit of
size $O(n^{1/2})\cdot 2^{n^{1/2}}$ computing $\chi_{[n]}$, with the hint to split the input into
$n^{1/2}$ blocks of size $n^{1/2}$, use part (a) twice and compress depth 4 to depth 3; the
exercise states the size only up to a constant factor. -/
theorem shared_block_parity_circuit (d w : ℕ) (hd : 0 < d) (hw : 0 < w) :
    let parity := fun (j : ℕ) (z : BoolCube j) => cubeChi j univ z
    let code := fun (u : BoolCube w) => decide (parity w u=1)
    let patterns := univ.filter fun b : BoolCube d => parity d b=1
    let clause := fun (x : Fin d → BoolCube w) (i : Fin d) (u : BoolCube w) => ∃ j,x i j≠u j
    let gate := fun (x : Fin d → BoolCube w) (b : BoolCube d) =>
      ∀ i u,code u≠b i → clause x i u
    (∀ x b,gate x b ↔ ∀ i,code (x i)=b i) ∧
      (∀ x,(∃ b∈patterns,gate x b) ↔ (∏ i,∏ j,cubeVal (x i j))=1) ∧
      Fintype.card (Fin d × BoolCube w)=d*2^w ∧ patterns.card=2^(d-1) ∧
      (∀ (b : BoolCube d) (i : Fin d),
        (univ.filter (fun u : BoolCube w => code u≠b i)).card=2^(w-1)) := by
  classical
  intro parity code patterns clause gate
  have half (k : ℕ) (hk : 0<k) (t : Bool) :
      (univ.filter (fun u : BoolCube k => parity k u=cubeVal t)).card=2^(k-1) := by
    let A := univ.filter fun u : BoolCube k => parity k u=cubeVal t
    let i : Fin k := ⟨0,hk⟩
    have flip u : flipCoord u i∈A ↔ u∉A := by
      simp only [A,mem_filter,mem_univ,true_and,parity,cubeChi_flipCoord,ite_true]
      cases t <;> rcases cubeChi_eq_one_or_neg_one univ u with h|h <;> norm_num [h]
    have inv := flipCoord_involutive i
    have eq : Aᶜ.image (flipCoord · i)=A := by
      ext u; constructor
      · rintro h; obtain ⟨v,hv,rfl⟩ := mem_image.mp h; exact (flip v).mpr (mem_compl.mp hv)
      · intro h; exact mem_image.mpr ⟨flipCoord u i,mem_compl.mpr (fun e => (flip u).mp e h),inv u⟩
    have count := (congrArg Finset.card eq).symm.trans (card_image_of_injective _ inv.injective)
    have total := card_add_card_compl A; rw [card_boolCube] at total
    have ex : 2^k=2^(k-1)*2 := by conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
    change A.card=_; omega
  have sign u : cubeVal (code u)=parity w u := by
    rcases cubeChi_eq_one_or_neg_one univ u with h|h <;> norm_num [code,parity,h]
  have all x b : gate x b ↔ ∀ i,code (x i)=b i := by
    constructor
    · intro g i; by_contra h; obtain ⟨j,ne⟩ := g i (x i) h; exact ne rfl
    · intro eq i u ne; change ∃ j,x i j≠u j; by_contra! h
      exact ne ((congrArg code (funext h)).symm.trans (eq i))
  have num : patterns.card=2^(d-1) := by
    have e := half d hd true
    convert e using 1
    congr 1
  refine ⟨all,?_,by simp,num,?_⟩
  · intro x; constructor
    · rintro ⟨b,hb,g⟩; have eq := funext ((all x b).mp g); rw [←eq] at hb
      have p := (mem_filter.mp hb).2; change (∏ i,cubeVal (code (x i)))=1 at p
      simpa only [sign,parity,cubeChi] using p
    · intro pos; refine ⟨fun i => code (x i),?_,(all ..).mpr (fun _ => rfl)⟩
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; change (∏ i,cubeVal (code (x i)))=1
      simpa only [sign,parity,cubeChi] using pos
  · intro b i; convert half w hw (!(b i)) using 2
    ext u; simp only [mem_filter,mem_univ,true_and]; rw [←sign]
    cases code u <;> cases b i <;> norm_num

end BooleanCube
