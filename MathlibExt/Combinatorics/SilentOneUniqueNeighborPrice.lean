/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Missing one-silent-key isolation panel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan counts unique neighbors of selected keys. We ask exactly
which integer changes remain hidden by the loss of one nonfull activation.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SilentOneUniqueNeighborPrice
open Finset

private def cold {I : Type*} [Fintype I] [DecidableEq I] (w : Finset I → ℤ) (T : Finset I) :=
  ∑ s∈Tᶜ.powerset,w s

/-- **Number of addresses seen by exactly one selected key.**
On a finite named key set, the integer inventory lists the number of addresses
with each exact resident set. For every active key count addresses that would
go cold on its removal but are not cold yet. An address with exactly one
active resident is counted just once. Empty resident sets are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan studies unique neighbors of selected keys. We observe these
counts on all but one specified activation panel. -/
def hits {I : Type*} [Fintype I] [DecidableEq I] (w : Finset I → ℤ) (T : Finset I) :=
  ∑ i∈T,((∑ s∈(T.erase i)ᶜ.powerset,w s)-(∑ s∈Tᶜ.powerset,w s))

private theorem step {I : Type*} [Fintype I] [DecidableEq I] (f g : Finset I → ℤ) (T : Finset I) :
    hits f T - hits g T = (∑ i ∈ T, (cold f (T.erase i) - cold g (T.erase i))) -
      T.card * (cold f T - cold g T) := by
  change (∑ i∈T,(cold f (T.erase i)-cold f T))-(∑ i∈T,(cold g (T.erase i)-cold g T))=_
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul]; ring

private theorem basis {I : Type*} [DecidableEq I] (o : I) (B : Finset I) :
    (∑ S∈B.powerset,if o∈S then (-1:ℤ)^(S.erase o).card else 0)=if B={o} then 1 else 0 := by
  by_cases h : o∈B
  · have eq := insert_erase h; let A := B.erase o; have no : o∉A := notMem_erase o B
    have never S (hs : S∈A.powerset) : o∉S := fun u ↦ no ((mem_powerset.mp hs) u)
    have first : (∑ S∈A.powerset,if o∈S then (-1:ℤ)^(S.erase o).card else 0)=0 :=
      sum_eq_zero (fun S hs ↦ ite_eq_right (never S hs))
    have second := sum_congr (s₁ := A.powerset) rfl (fun S hs ↦ show
      (if o ∈ insert o S then (-1:ℤ)^((insert o S).erase o).card else 0) =
        (-1:ℤ)^S.card by simp [never S hs])
    change insert o A = B at eq
    rw [←eq, sum_powerset_insert no, first, zero_add, second, sum_powerset_neg_one_pow_card]
    by_cases e : A=∅
    · simp [e]
    · have nz : insert o A ≠ {o} := fun u ↦ e (by
        have z := congrArg (fun S : Finset I ↦ S.erase o) u
        simpa [no] using z)
      simp [e,nz]
  · have ne : B≠{o} := fun e ↦ h (by simp [e]); rw [ite_eq_right ne]
    exact sum_eq_zero fun S hs ↦ ite_eq_right (fun u ↦ h ((mem_powerset.mp hs) u))

/-- **The missing one-silent reading changes only in steps of $n(n-1)$, and all steps occur.**
There are finitely many keys, at least two, and the lost activation contains
all except a named key. The full activation is still visible. Compare
nonnegative integer address inventories of equal total size and require all
other unique-neighbor measurements to agree. Their missing-reading difference
is exactly minus $n(n-1)$ times their empty-address difference. Conversely
every integer empty-address difference occurs under these conditions, with
no imposed upper limit on the common directory size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan considers neighbors with a single incident edge from the
active set. Retaining the full panel links a lost proper-panel reading to a second, unobserved
inventory cell. -/
theorem price {I : Type*} [Fintype I] [DecidableEq I] (o : I) (many : 2 ≤ Fintype.card I) :
    let U := (univ : Finset I); let H := U.erase o; let n : ℤ := Fintype.card I
    let same := fun f g : Finset I → ℤ ↦ (∑ S,f S)=(∑ S,g S) ∧ ∀ T,T≠H → hits f T=hits g T
    (∀ f g,(∀ S,0≤f S ∧ 0≤g S) → same f g →
      hits f H-hits g H= -n*(n-1)*(f ∅-g ∅)) ∧
    ∀ k : ℤ,∃ f g,(∀ S,0≤f S ∧ 0≤g S) ∧ same f g ∧ f ∅-g ∅=k := by
  classical
  intro U H n same
  have memU (i : I) : i∈U := mem_univ _
  have inH (i : I) : i∈H ↔ i≠o := by simp [H,U]
  have UH : U≠H := fun e ↦ ((inH o).mp (e ▸ memU o)) rfl
  have hcard : (H.card : ℤ) = n-1 := by
    dsimp [H,U,n]
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega)]; norm_num
  have eH : ∅≠H := by
    intro e; rw [←e] at hcard; change (0:ℤ)=(Fintype.card I:ℤ)-1 at hcard; omega
  have eraseAny (S : Finset I) (i : I) : S.erase i≠U := by
    intro e; have h := memU i; rw [←e] at h; exact notMem_erase i S h
  have eraseTop i := eraseAny U i
  have eOne i : U.erase i=H ↔ i=o := by
    constructor
    · intro h; by_contra ne; have z := (inH i).mpr ne; rw [←h] at z; simp at z
    · rintro rfl; rfl
  have away T i (sub : T≠U) (hi : i∈T) : T.erase i≠H := by
    intro e; have h : i∉H := e ▸ notMem_erase i T
    have io : i=o := by by_contra ne; exact h ((inH i).mpr ne)
    subst i; apply sub; rw [←insert_erase hi,e]; exact insert_erase (memU o)
  constructor
  · intro f g _ obs; let C := fun T ↦ cold f T-cold g T
    have vanish T (ht : T≠U) (hs : T≠H) : C T=0 := by
      induction T using Finset.strongInductionOn with
      | _ T ih =>
        by_cases e : T=∅
        · subst T; dsimp [C,cold]; simp [obs.1]
        have z := step f g T; rw [obs.2 T hs,sub_self] at z
        have zero i (h : i ∈ T) : C (T.erase i) = 0 :=
          ih _ (erase_ssubset h) (eraseAny T i) (away _ _ ht h)
        change 0=(∑ i∈T,C (T.erase i))-T.card*C T at z
        rw [sum_eq_zero zero,zero_sub] at z
        have nz : (T.card : ℤ) ≠ 0 := by
          exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e)
        exact (mul_eq_zero.mp (show (T.card : ℤ)*C T=0 by omega)).resolve_left nz
    have single : (∑ i ∈ U, C (U.erase i)) = C H :=
      sum_eq_single o (fun i _ ne ↦ vanish _ (eraseTop _) (fun z ↦ ne ((eOne i).mp z)))
        (by simp [U])
    have top := step f g U; rw [obs.2 U UH,sub_self] at top
    change 0=(∑ i∈U,C (U.erase i))-n*C U at top; rw [single] at top
    have val : C U=f ∅-g ∅ := by simp [C,cold,U]
    have h := step f g H; change _=(∑ i∈H,C (H.erase i))-H.card*C H at h
    rw [sum_eq_zero (fun i hi ↦ vanish _ (eraseAny H i) (away _ _ (Ne.symm UH) hi)),hcard] at h
    rw [show C H=n*C U by linarith only [top],val] at h; linear_combination h
  · intro k
    let d := fun S : Finset I ↦ k*(-1:ℤ)^S.card +
      n*k*(if o ∈ S then (-1:ℤ)^(S.erase o).card else 0)
    let f := fun S ↦ max (d S) 0; let g := fun S ↦ max (-d S) 0
    have diff S : f S-g S=d S := by dsimp [f,g]; cases le_total (d S) 0 <;> grind
    have census T : cold f T-cold g T=(if T=U then k else 0)+(if T=H then n*k else 0) := by
      dsimp only [cold]; rw [←sum_sub_distrib]; simp_rw [diff]; dsimp only [d]
      rw [sum_add_distrib,←mul_sum,←mul_sum,sum_powerset_neg_one_pow_card,basis]
      have first : Tᶜ=∅ ↔ T=U := by simp [U]
      have second : Tᶜ={o} ↔ T=H := by
        have hc : Hᶜ={o} := by simp [H,U,compl_erase]
        rw [←hc]; exact compl_inj_iff
      simp only [first,second]; split_ifs <;> ring
    refine ⟨f,g,fun S ↦ ⟨le_max_right ..,le_max_right ..⟩,⟨?_,?_⟩,?_⟩
    · have z := census ∅; have eU : ∅≠U := by intro e; have h := memU o; rw [←e] at h; simp at h
      rw [ite_eq_right eU,ite_eq_right eH,zero_add] at z; apply sub_eq_zero.mp; simpa [cold] using z
    · intro T lost; apply sub_eq_zero.mp; rw [step]
      simp_rw [census]; rw [ite_eq_right lost,add_zero]
      by_cases top : T=U
      · subst T; rw [ite_eq_left rfl]; simp_rw [ite_eq_right (eraseTop _),zero_add,eOne]; simp [U,n]
      · rw [ite_eq_right top,mul_zero,sub_zero]; apply sum_eq_zero; intro i hi
        rw [ite_eq_right (eraseAny T i),ite_eq_right (away _ _ top hi)]; ring
    · simpa [d] using diff ∅

end MathlibExt.Combinatorics.SilentOneUniqueNeighborPrice
