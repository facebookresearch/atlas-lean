/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Couplings of all edge samplers on an odd ring -/

@[expose] public section
namespace RingCouplings
open Finset

/-- **Each edge outcome chooses its left endpoint, its right endpoint, or a private fallback.**
There are $2r+1$ cyclic names and a uniform bank of $M$ tickets. On row $i$ the event for its
left endpoint is $L_i$ and for its right endpoint is $R_{i+1}$. The two events cannot overlap;
the unused tickets give the fallback, different in every row. The two tables of endpoint
stocks are prescribed independently. Agreement at name $i$ is the overlap of $L_i$ and $R_i$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random outputs on
finite seeds. The ring rows are local. Defined here. -/
def bank (r M : ℕ) (a b : Fin (2 * r + 1) → ℕ) (L R : Fin (2 * r + 1) → Finset (Fin M)) :=
  ∀ i, (L i).card = a i ∧ (R i).card = b i ∧ Disjoint (L i) (R (i + 1))

private def arc {M : ℕ} (pos : 0 < M) (s h : ℕ) : Finset (Fin M) :=
  (range h).image (fun j => ⟨(s + j) % M,Nat.mod_lt _ pos⟩)

private theorem arcSize {M : ℕ} (pos : 0 < M) (s h : ℕ) (width : h ≤ M) :
    (arc pos s h).card = h := by
  rw [arc,card_image_of_injOn,card_range]; intro i hi j hj eq
  have z : s + i ≡ s + j [MOD M] := congrArg Fin.val eq
  have e:=Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n:=M) s) z
  change i % M = j % M at e
  rwa [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le width),
    Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le width)] at e

private theorem apart {M : ℕ} (pos : 0 < M) {s t g h k : ℕ} (step : t ≡ s + g [MOD M])
    (lo : h ≤ g) (hi : g + k ≤ M) : Disjoint (arc pos s h) (arc pos t k) := by
  apply disjoint_left.mpr; intro z hz ht
  obtain ⟨i,im,rfl⟩:=mem_image.mp hz; obtain ⟨j,jm,same⟩:=mem_image.mp ht
  have eq : t + j ≡ s + i [MOD M] := congrArg Fin.val same
  have e : s + (g + j) ≡ s + i [MOD M] := by
    simpa only [add_assoc] using (step.add_right j).symm.trans eq
  have a:=Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n:=M) s) e
  have x:=mem_range.mp im; have y:=mem_range.mp jm; change (g + j) % M = i % M at a
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at a; omega

private theorem distribute {I : Type*} (S : Finset I) (lo hi : I → ℕ)
    (bounds : ∀ i ∈ S, lo i ≤ hi i) (n : ℕ) (a : (∑ i ∈ S, lo i) ≤ n) (b : n ≤ ∑ i ∈ S, hi i) :
    ∃ g : I → ℕ, (∀ i ∈ S, lo i ≤ g i ∧ g i ≤ hi i) ∧ (∑ i ∈ S, g i) = n := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty => simp_all
  | @insert j S fresh ih =>
    rw [sum_insert fresh] at a b; let x:=max (lo j) (n - ∑ i ∈ S, hi i)
    have big:=bounds j (mem_insert_self ..)
    have total:=sum_le_sum (s:=S) (fun i h => bounds i (mem_insert_of_mem h))
    have cap : lo j ≤ x ∧ x ≤ hi j ∧ x ≤ n := by dsimp only [x]; omega
    obtain ⟨g,ok,mass⟩:=ih (fun i h => bounds i (mem_insert_of_mem h)) (n - x)
      (by dsimp only [x]; omega) (by dsimp only [x]; omega)
    refine ⟨Function.update g j x,?_,?_⟩
    · intro i hi; rcases mem_insert.mp hi with rfl|m
      · simpa using And.intro cap.1 cap.2.1
      · have ne : i ≠ j := fun e => fresh (e ▸ m); simpa [ne] using ok i m
    · rw [sum_insert fresh,Function.update_self]; have eq :
          (∑ i ∈ S,Function.update g j x i) = ∑ i ∈ S, g i := by
        apply sum_congr rfl; intro i mem; have ne : i ≠ j := fun e => fresh (e ▸ mem)
        exact Function.update_of_ne ne ..
      rw [eq,mass]; omega

private theorem seeds {r M : ℕ} (pos : 0 < M) (h : Fin (2 * r + 1) → ℕ)
    (nearby : ∀ i, h i + h (i + 1) ≤ M) (total : (∑ i, h i) ≤ r * M) :
    ∃ S : Fin (2 * r + 1) → Finset (Fin M), ∀ i, (S i).card = h i ∧ Disjoint (S i) (S (i + 1)) := by
  classical
  let n:=2 * r + 1; let b:=fun i : Fin n => M - h (i + 1)
  have next : (∑ i : Fin n,h (i + 1)) = ∑ i, h i := by
    simpa only [finRotate_apply] using Equiv.sum_comp (finRotate n) h
  have bounds i : h i ≤ b i := by dsimp only [b]; have e:=nearby i; omega
  have sum : (∑ i, b i) + (∑ i, h i) = n * M := by
    rw [←next,←sum_add_distrib]; have eq i : b i + h (i + 1) = M := by
      dsimp only [b]; have e:=nearby i; omega
    simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have enough : r * M ≤ ∑ i, b i := by dsimp only [n] at sum; nlinarith
  obtain ⟨g,ok,len⟩:=distribute univ h b (fun i _ => bounds i) _ total enough
  let pref:=fun k => ∑ j ∈ range k,g (Fin.ofNat n j)
  have shift k : pref (k + 1) = pref k + g (Fin.ofNat n k) := sum_range_succ ..
  have full : pref n = r * M := by
    have e:=Fin.sum_univ_eq_sum_range (fun j => g (Fin.ofNat n j)) n
    have eq (i : Fin n) : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    dsimp only [pref]; rw [←e]; simpa only [eq] using len
  refine ⟨fun i => arc pos (pref i.val) (h i),?_⟩; intro i
  have ⟨left,right⟩:=ok i (mem_univ _); have bound:=nearby i
  refine ⟨arcSize pos _ _ (by omega),apart pos ?_ left (by dsimp only [b] at right; omega)⟩
  have atI : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have sh:=shift i.val; rw [atI] at sh; rw [←sh,Fin.val_add_one]
  split_ifs with last
  · subst i; change pref 0 ≡ pref n [MOD M]; rw [full]; simp [pref,Nat.ModEq]
  · rfl

private theorem limit {r M : ℕ} (S : Fin (2 * r + 1) → Finset (Fin M))
    (apart : ∀ i, Disjoint (S i) (S (i + 1))) : (∑ i, (S i).card) ≤ r * M := by
  classical
  let v:=fun i x => if x ∈ S i then 1 else 0
  have row i : ∑ x : Fin M, v i x = (S i).card := by simp [v]
  have col (x : Fin M) : (∑ i, v i x) ≤ r := by
    have nearby i : v i x + v (i + 1) x ≤ 1 := by
      dsimp only [v]; split_ifs <;> first
        | decide
        | exfalso; exact disjoint_left.mp (apart i) (by assumption) (by assumption)
    have sum:=sum_le_sum (s:=univ) (fun i _ => nearby i)
    have rot : (∑ i : Fin (2 * r + 1), v (i + 1) x) = ∑ i, v i x := by
      simpa only [finRotate_apply] using Equiv.sum_comp (finRotate _) (fun i => v i x)
    rw [sum_add_distrib,rot] at sum
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id] at sum
    omega
  simp_rw [←row]; rw [sum_comm]; simpa [mul_comm] using sum_le_sum (s:=univ) (fun x _ => col x)

private theorem enlarge {M : ℕ} (S T : Finset (Fin M)) (sep : Disjoint S T) (a b : ℕ)
    (lo : S.card ≤ a) (hi : T.card ≤ b) (room : a + b ≤ M) :
    ∃ X Y : Finset (Fin M), S ⊆ X ∧ T ⊆ Y ∧ X.card = a ∧ Y.card = b ∧ Disjoint X Y := by
  classical
  obtain ⟨P,free,pc⟩:=exists_subset_card_eq (s:=(S ∪ T)ᶜ) (n:=a - S.card) (by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint sep]; omega)
  have ps : Disjoint S P := disjoint_left.mpr
    (fun x hx px => mem_compl.mp (free px) (mem_union_left _ hx))
  have pt : Disjoint P T := disjoint_left.mpr
    (fun x px hx => mem_compl.mp (free px) (mem_union_right _ hx))
  let X:=S ∪ P
  have size : X.card = a := by dsimp only [X]; rw [card_union_of_disjoint ps,pc]; omega
  have xt : Disjoint X T := disjoint_union_left.mpr ⟨sep,pt⟩
  obtain ⟨D,sub,dc⟩:=exists_subset_card_eq (s:=(X ∪ T)ᶜ) (n:=b - T.card) (by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint xt,size]; omega)
  have td : Disjoint T D := disjoint_left.mpr
    (fun x h hx => mem_compl.mp (sub hx) (mem_union_right _ h))
  have xd : Disjoint X D := disjoint_left.mpr
    (fun x h hx => mem_compl.mp (sub hx) (mem_union_left _ h))
  exact ⟨X,T ∪ D,subset_union_left,subset_union_left,size,
    by rw [card_union_of_disjoint td,dc]; omega,
    disjoint_union_right.mpr ⟨xt,xd⟩⟩

/-- **One integral odd-ring inequality completes all common-seed agreement budgets.**
The ring has $2r+1$ names for $r$ at least two. Its finite uniform seed bank is nonempty. Each
row's two endpoint ticket stocks fit the bank, and all other tickets get its private fallback.
The two incident endpoint stocks at a name may differ. Prescribe a lower bound on their number
of agreements no larger than either stock. One bank meets all these lower bounds exactly when
the sum of the requests is at most $r$ times its size. In particular taking each smaller
incident stock tests all separate maximal agreements without multiplying the denominator.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies shared random
executions. The integral ring agreement criterion is local. Proved here. -/
theorem criterion (r M : ℕ) (long : 2 ≤ r) (pos : 0 < M) (a b h : Fin (2 * r + 1) → ℕ)
    (feasible : ∀ i, a i + b (i + 1) ≤ M) (requested : ∀ i, h i ≤ a i ∧ h i ≤ b i) :
    (∃ L R, bank r M a b L R ∧ ∀ i, h i ≤ (L i ∩ R i).card) ↔ (∑ i, h i) ≤ r * M := by
  classical
  have _ringSize := Nat.mul_le_mul_left 2 long
  constructor
  · rintro ⟨L,R,bk,ok⟩; apply (sum_le_sum (s:=univ) (fun i _ => ok i)).trans
    exact limit _ (fun i => (bk i).2.2.mono inter_subset_left inter_subset_right)
  · intro total
    obtain ⟨S,stock⟩:=seeds pos h (fun i => by
      have x:=requested i; have y:=requested (i + 1); have z:=feasible i; omega) total
    choose L V ls vs lc vc dis using fun i =>
      enlarge (S i) (S (i + 1)) (stock i).2 (a i) (b (i + 1))
      (by rw [(stock i).1]; exact (requested i).1)
      (by rw [(stock _).1]; exact (requested _).2) (feasible _)
    let R:=fun i => V (i - 1)
    refine ⟨L,R,fun i => ⟨lc i,by simpa [R] using vc (i - 1),by simpa [R] using dis i⟩,?_⟩
    intro i; rw [←(stock i).1]; apply card_le_card; apply subset_inter (ls i)
    simpa only [R,sub_add_cancel] using vs (i - 1)


/-- **Deleting a row breaks the first integral obstruction, at every odd ring length.**
There are $2r+1$ names with $r$ at least two. Give every endpoint of every row $r+1$ tickets
on a bank of $2r+3$, leaving one private fallback in each row. Maximal agreement at all names
is impossible by exactly one ticket beyond the total budget. For any named omitted row, all
other rows can be sampled simultaneously from that same bank and the two endpoint events at
every remaining shared name coincide. Removing more rows cannot invalidate this realization.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies shared draws. The
unbounded minimal obstruction is local. Proved here. -/
theorem critical (r : ℕ) (long : 2 ≤ r) :
    let n:=2 * r + 1; let M:=2 * r + 3; let h:=r + 1
    (n * h = r * M + 1) ∧ ¬(∃ L R, bank r M (fun _ => h) (fun _ => h) L R ∧
        ∀ i, h ≤ (L i ∩ R i).card) ∧
      ∀ omitRow : Fin n, ∃ E : Fin n → Finset (Fin M), (∀ i, (E i).card = h) ∧
        ∀ i, i ≠ omitRow → Disjoint (E i) (E (i + 1)) := by
  classical
  intro n M h; have eq : n * h = r * M + 1 := by dsimp [n,h,M]; ring
  refine ⟨eq,?_,?_⟩
  · rw [criterion r M long (by dsimp [M]; omega) _ _ (fun _ => h) (by dsimp [h,M]; omega)
      (fun _ => ⟨le_rfl,le_rfl⟩)]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    change ¬n * h ≤ r * M; omega
  · intro k; let pos : 0 < M := by dsimp [M]; omega
    let A:=arc pos 0 h; let B:=arc pos h h
    have dis : Disjoint A B :=
      apart pos (s:=0) (g:=h) (by rw [zero_add]) le_rfl (by dsimp [h,M]; omega)
    let root:=k + 1
    let idx:=fun i : Fin n => (i - root).val
    let E:=fun i => if idx i % 2 = 0 then A else B
    have sizes (s : ℕ) := arcSize pos s h (by dsimp [h,M]; omega)
    refine ⟨E,fun i => by dsimp only [E]; split_ifs <;> apply sizes,?_⟩
    intro i ne
    have back : (i - root : Fin n) + 1 = (i + 1) - root := by abel
    have last : (i - root : Fin n) ≠ Fin.last (2 * r) := by
      intro eq'
      have wrap : (i - root : Fin n) + 1 = 0 := by
        rw [eq']; apply Fin.ext; rw [Fin.val_add_one]; simp
      rw [back] at wrap
      have equal : i + 1 = root := sub_eq_zero.mp wrap; exact ne (add_right_cancel equal)
    have advance : idx (i + 1) = idx i + 1 := by
      dsimp only [idx]; rw [←back,Fin.val_add_one,ite_eq_right last]
    dsimp only [E]; rw [advance]; split_ifs <;> first | exact dis | exact dis.symm | omega

end RingCouplings
