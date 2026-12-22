/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Blind arity and ranking of a copy-or-maximum sampler -/

@[expose] public section
namespace MaxCopy
open Finset

/-- **Mix a copy with the maximum of a fixed number of proposals.**
The tournament uses $k+2$ independent proposals. With the complementary probability
the selector simply emits one fresh proposal.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite randomized
computations. The mixed cumulative readout is local. Defined here. -/
def curve (s : ℚ) (k : Nat) (x : ℚ) := (1-s)*x+s*x^(k+2)

/-- **Two interior cuts separate arity from dilution, whereas one interior cut need not.**
For a positive selection probability no greater than one, compare the observed
cumulative masses at two positive distinct ordered input levels below one. They
identify the integer arity and the mixing probability. With only the midpoint
cut the two stated distinct positive settings give the same readout.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies random choices. The
arity and dilution inverse is local. Proved here. -/
theorem arity (x y s t : ℚ) (hx : 0 < x) (xy : x < y) (hy : y < 1) (hs : 0 < s)
    (a b : Nat) (ex : curve s a x = curve t b x) (ey : curve s a y = curve t b y) :
    a=b ∧ s=t ∧ curve (3/4) 0 (1/2)=curve (1/2) 1 (1/2) := by
  let G := fun n (v : ℚ) => ∑ i ∈ range n,v^i
  have obs v (p : 0 < v) (l : v < 1) (h : curve s a v=curve t b v) : s*G (a+1) v=t*G (b+1) v := by
    have factor k (q : ℚ) : v-curve q k v=q*v*(1-v)*G (k+1) v := by
      have e := geom_sum_mul v (k+1); dsimp [curve,G]; rw [show k+2=k+1+1 by omega,pow_succ]
      linear_combination q*v*e
    have e := (factor a s).symm.trans ((congrArg (v-·) h).trans (factor b t))
    apply mul_left_cancel₀ (mul_ne_zero p.ne' (sub_pos.mpr l).ne'); linear_combination e
  have X := obs x hx (xy.trans hy) ex; have Y := obs y (hx.trans xy) hy ey
  have gap m n (hm : 0 < m) (mn : m < n) : G m x*G n y>G m y*G n x := by
    have last j (le : m≤j) : G m x*y^j>G m y*x^j := by
      dsimp [G]; rw [sum_mul,sum_mul]; apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne')
      intro i mem; have ij := (mem_range.mp mem).trans_le le
      obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le ij.le; rw [eq,pow_add,pow_add]
      have pos : 0 < k := by omega
      have strict := pow_lt_pow_left₀ xy hx.le pos.ne'
      nlinarith [mul_pos (mul_pos (pow_pos hx i) (pow_pos (hx.trans xy) i)) (sub_pos.mpr strict)]
    have weak k (le : m≤k) : G m y*G k x≤G m x*G k y := by
      induction k,le using Nat.le_induction with
      | base => rw [mul_comm]
      | succ k h ih => dsimp only [G] at *; rw [sum_range_succ,sum_range_succ]; nlinarith [last k h]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have v := weak k (by omega); have t := last k (by omega)
    change _*(∑ i ∈ range (k+1),y^i)>_* (∑ i ∈ range (k+1),x^i)
    rw [sum_range_succ,sum_range_succ]; nlinarith
  have id : G (a+1) x*G (b+1) y=G (a+1) y*G (b+1) x := by
    apply mul_left_cancel₀ hs.ne'; linear_combination G (b+1) y*X-G (b+1) x*Y
  have ab : a=b := by
    rcases lt_trichotomy a b with h|h|h
    · have := gap (a+1) (b+1) (by omega) (by omega); linarith
    · exact h
    · have := gap (b+1) (a+1) (by omega) (by omega); nlinarith
  subst b; have gp : 0 < G (a+1) x := sum_pos' (fun i _ => (pow_pos hx i).le) ⟨0,by simp,by simp⟩
  exact ⟨rfl,mul_right_cancel₀ gp.ne' X,by norm_num [curve]⟩

/-- **The output histogram determines the hidden order, arity and dilution.**
There are at least three labels, all with positive known input probability. Two
rankings and two copy-or-maximum mechanisms fit the same output masses at every
rank cut. Then the order comparisons agree, the arities agree, and the two
positive mixing probabilities agree. No pairwise preference or individual
comparison result is supplied.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies randomized
computation. The single-histogram identification is local. Proved here. -/
theorem histogram (n : Nat) (p q : Fin (n + 3) → ℚ) (P : ∀ i, 0 < p i) (norm : ∑ i, p i = 1)
    (rank alt : Equiv.Perm (Fin (n + 3))) (s t : ℚ) (S : 0 < s ∧ s ≤ 1) (T : 0 < t ∧ t ≤ 1)
    (a b : Nat) :
    let pre := fun (r : Equiv.Perm (Fin (n + 3))) (v : Fin (n + 3) → ℚ) (k : Nat) =>
      ∑ i,if (r i).val < k then v i else 0
    let fits := fun r u m => ∀ k≤n+3,pre r q k=curve u m (pre r p k)
    fits rank s a → fits alt t b → (∀ i j,rank i < rank j ↔ alt i < alt j) ∧ a=b ∧ s=t := by
  classical
  intro pre fits law other
  have step r v k (j : Fin (n + 3)) (hj : (r j : Fin (n + 3)).val=k) :
      pre r v (k+1)=pre r v k+v j := by
    have eq i : (if (r i).val < k+1 then v i else 0)=(if (r i).val < k then v i else 0)+
        (if i=j then v j else 0) := by
      by_cases e : i=j; · simp [e,hj]
      have ne : (r i).val≠k := fun h => e (r.injective (Fin.ext (h.trans hj.symm)))
      split_ifs <;> first | omega | simp_all
    dsimp [pre]; simp_rw [eq]; rw [sum_add_distrib]; simp
  have mono r : Monotone (pre r p) := by
    intro i j h; apply sum_le_sum; intro v _; split_ifs <;> first | omega | rfl | exact (P _).le
  have nn r k : 0≤pre r p k := by
    apply sum_nonneg; intro j _; split_ifs <;> first | exact (P _).le | exact le_rfl
  have sorted r u m (pos : 0 < u) (ok : fits r u m) i j (ij : r i < r j) : q i/p i < q j/p j := by
    let x:=pre r p (r i).val; let y:=pre r p (r j).val
    have fitBin z : q z/p z=(1-u)+u*(∑ k ∈ range (m+2),
        (pre r p (r z).val+p z)^k*(pre r p (r z).val)^(m+1-k)) := by
      have A := ok (r z).val (r z).isLt.le
      have B := ok ((r z).val+1) (by have := (r z).isLt; omega)
      rw [step r q _ z rfl,step r p _ z rfl] at B
      have id := geom_sum₂_mul (pre r p (r z).val+p z) (pre r p (r z).val) (m+2)
      rw [show m+2-1=m+1 by omega,add_sub_cancel_left] at id
      apply (div_eq_iff (P _).ne').2; dsimp [curve] at A B
      linear_combination B-A-u*id
    rw [fitBin,fitBin]; apply add_lt_add_right; apply mul_lt_mul_of_pos_left _ pos
    have xx : pre r p (r i).val+p i≤pre r p (r j).val :=
      (step r p _ i rfl) ▸ mono r (by omega : (r i).val+1≤(r j).val)
    have yy : pre r p (r i).val+p i < pre r p (r j).val+p j := by linarith [P i,P j]
    have xy := mono r ij.le; apply sum_lt_sum
    · intro k _; exact mul_le_mul
        (pow_le_pow_left₀ (add_nonneg (nn ..) (P i).le) yy.le k)
        (pow_le_pow_left₀ (nn ..) xy _) (pow_nonneg (nn ..) _)
        (pow_nonneg (add_nonneg (nn ..) (P j).le) _)
    · refine ⟨m+1,mem_range.mpr (by omega),?_⟩
      simpa only [Nat.sub_self,pow_zero,mul_one] using
        pow_lt_pow_left₀ yy (by linarith [nn r (r i).val,P i]) (by omega : m+1≠0)
  have ord i j : rank i < rank j ↔ alt i < alt j := by
    constructor <;> intro h <;> by_contra! opp <;> rcases lt_or_eq_of_le opp with rev|eq
    · exact (sorted _ _ _ S.1 law i j h).asymm (sorted _ _ _ T.1 other j i rev)
    · exact h.ne (congrArg rank (alt.injective eq).symm)
    · exact (sorted _ _ _ T.1 other i j h).asymm (sorted _ _ _ S.1 law j i rev)
    · exact h.ne (congrArg alt (rank.injective eq).symm)
  have same i v : pre rank v (rank i).val=pre alt v (alt i).val := by
    apply sum_congr rfl; intro j _; simp only [←Fin.lt_def,ord]
  have compare i : curve s a (pre rank p (rank i).val)=curve t b (pre rank p (rank i).val) := by
    rw [←law _ (rank i).isLt.le,same i q,other _ (alt i).isLt.le,←same i p]
  let j := rank.symm ⟨1,by omega⟩; let k := rank.symm ⟨2,by omega⟩
  have edge z (hz : z < n+3) : pre rank p z < pre rank p (z+1) := by
    let v := rank.symm ⟨z,hz⟩; rw [step rank p z v (by simp [v])]; linarith [P v]
  have top : pre rank p (n+3)=1 := by simpa [pre] using norm
  have X : 0 < pre rank p 1 := by linarith [edge 0 (by omega),nn rank 0]
  have Y := edge 1 (by omega); have Z : pre rank p 2 < 1 := by
    have h := edge 2 (by omega); rw [←top]; exact h.trans_le (mono _ (by omega))
  have c := compare j; have d := compare k
  simp only [j,k,Equiv.apply_symm_apply] at c d
  exact ⟨ord,(arity _ _ _ _ X Y Z S.1 a b c d).1,(arity _ _ _ _ X Y Z S.1 a b c d).2.1⟩

end MaxCopy
