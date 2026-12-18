/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.SymmDiff
import Mathlib.Tactic

/-!
# Fixed-denominator parity coupling of empirical bit panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan models finite uniform seed samplers. The integral coupling
and parity obstruction for several column inventories are derived here.
-/

@[expose] public section

namespace MathlibExt.Probability.IntegralParityPanel
open Finset
open scoped symmDiff

-- e and o are the least mismatch bills at an even and an odd reference word,
-- with an extra option of paying N to reverse the parity of a reference.
private def bounds (N : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,N)
  | c::cs => let (e,o) := bounds N cs
             (min (e+c) (o+(N-c)),min (o+c) (e+(N-c)))

private theorem invariant (N : ℕ) (cs : List ℕ) (stock : ∀ c ∈ cs, c ≤ N) :
    let (e,o) := bounds N cs
    N≤e+o ∧ e%2=cs.sum%2 ∧ o%2=(N+cs.sum)%2 := by
  induction cs with
  | nil => simp [bounds]
  | cons c cs ih =>
    have h := stock c (by simp); obtain ⟨cover,ev,od⟩ := ih (fun j hj ↦ stock j (by simp [hj]))
    simp only [bounds,List.sum_cons] at *
    omega

private theorem join {N c k : ℕ} (F : Finset (Fin N)) (cN : c ≤ N) (kN : k ≤ N) :
    (∃ D : Finset (Fin N),D.card=c ∧ (F ∆ D).card=k) ↔
      (F.card+c)%2=k%2 ∧ F.card≤k+c ∧ c≤k+F.card ∧ k≤F.card+c ∧ k+F.card+c≤2*N := by
  classical
  have fN : F.card≤N := by simpa using F.card_le_univ
  constructor
  · rintro ⟨D,rfl,rfl⟩
    have d : Disjoint (F\D) (D\F) := by
      apply disjoint_left.mpr
      intro i hi hi'
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hi').1
    have u := card_union_add_card_inter F D
    have ub : (F∪D).card≤N := by
      simpa using (F∪D).card_le_univ
    have a := card_sdiff_add_card_inter F D; have b := card_sdiff_add_card_inter D F
    rw [inter_comm D F] at b; rw [Finset.symmDiff_def,card_union_of_disjoint d]; omega
  · rintro ⟨par,h₁,h₂,h₃,h₄⟩
    let j := (F.card+c-k)/2
    have jf : j≤F.card := by dsimp [j]; omega
    have jc : j≤c := by dsimp [j]; omega
    have bound : c-j≤Fᶜ.card := by rw [card_compl,Fintype.card_fin]; dsimp [j]; omega
    obtain ⟨A,af,sizeA⟩ := exists_subset_card_eq jf
    obtain ⟨B,bf,sizeB⟩ := exists_subset_card_eq bound
    have bdis : Disjoint F B := by
      apply disjoint_left.mpr
      intro i hi bi
      exact (mem_compl.mp (bf bi)) hi
    have dis : Disjoint A B := bdis.mono_left af
    have e : F ∆ (A∪B)=(F\A)∪B := by
      ext i
      simp only [mem_symmDiff,mem_union,mem_sdiff]
      have x := @af i
      have y := @bf i
      simp only [mem_compl] at y
      tauto
    refine ⟨A∪B,?_,?_⟩
    · rw [card_union_of_disjoint dis,sizeA,sizeB]; omega
    · rw [e,card_union_of_disjoint (bdis.mono_left (sdiff_subset ..)),card_sdiff_of_subset
        af,sizeA,sizeB]
      dsimp [j]
      omega

private def actual {N : ℕ} (cs : List ℕ) (F : Finset (Fin N)) : Prop :=
  ∃ bank : List (Finset (Fin N)),bank.map card=cs ∧ bank.foldr (· ∆ ·) ∅=F

private theorem addColumn {N : ℕ} (cs : List ℕ) (F : Finset (Fin N)) (c : ℕ) :
    actual (c::cs) F ↔ ∃ D : Finset (Fin N),D.card=c ∧ actual cs (F ∆ D) := by
  constructor
  · rintro ⟨b,stock,xor⟩; cases b with
    | nil => simp at stock
    | cons D tail =>
      rcases List.cons.inj stock with ⟨sz,rest⟩; refine ⟨D,sz,tail,rest,?_⟩
      change D ∆ tail.foldr _ ∅=F at xor; rw [←xor,symmDiff_comm D,symmDiff_symmDiff_cancel_right]
  · rintro ⟨D,sz,b,stock,xor⟩; refine ⟨D::b,by simp [stock,sz],?_⟩
    change D ∆ b.foldr _ ∅=F; rw [xor,symmDiff_comm D,symmDiff_symmDiff_cancel_right]

private theorem build (N : ℕ) (cs : List ℕ) (stock : ∀ c ∈ cs, c ≤ N) (F : Finset (Fin N)) :
    actual cs F ↔ F.card%2=cs.sum%2 ∧ F.card≤(bounds N cs).1 ∧ N≤F.card+(bounds N cs).2 := by
  induction cs generalizing F with
  | nil =>
    simp only [bounds,List.sum_nil]; constructor
    · rintro ⟨b,map,eq⟩
      have e : b=[] := List.map_eq_nil_iff.mp map
      subst b
      simp at eq
      simp [←eq]
    · rintro ⟨_,h,_⟩; have e : F=∅ := card_eq_zero.mp (by omega); exact ⟨[],rfl,e.symm⟩
  | cons c cs ih =>
    have cN := stock c (by simp); have valid (j) (hj : j∈cs) := stock j (by simp [hj])
    have fN : F.card≤N := by simpa using F.card_le_univ
    let e := (bounds N cs).1; let o := (bounds N cs).2
    have inv := invariant N cs valid
    change N≤e+o ∧ e%2=cs.sum%2 ∧ o%2=(N+cs.sum)%2 at inv
    rw [addColumn]
    change _ ↔ F.card%2=(c+cs.sum)%2 ∧ F.card≤min (e+c) (o+(N-c)) ∧ N≤F.card+min (o+c) (e+(N-c))
    constructor
    · rintro ⟨D,sz,ok⟩; let k := (F ∆ D).card
      have kN : k≤N := by simpa [k] using (F ∆ D).card_le_univ
      have ⟨p,b₁,b₂⟩ := (ih valid _).1 ok
      change k%2=cs.sum%2 at p; change k≤e at b₁; change N≤k+o at b₂
      obtain ⟨par,h₁,h₂,h₃,h₄⟩ := (join F cN kN).1 ⟨D,sz,rfl⟩; omega
    · rintro ⟨par,b₁,b₂⟩
      let k := max (N-o) (max (F.card-c) (c-F.card))
      have kN : k≤N := by dsimp [k]; omega
      have kp : k%2=cs.sum%2 := by dsimp [k]; omega
      obtain ⟨D,sz,dist⟩ := (join F cN kN).2 (by dsimp [k] at *; omega)
      refine ⟨D,sz,(ih valid _).2 ?_⟩; rw [dist]; change k%2=cs.sum%2 ∧ k≤e ∧ N≤k+o
      exact ⟨kp,by dsimp [k]; omega,by dsimp [k]; omega⟩

/-- **Mismatch bill of an all-ticket reference pattern.**
For $N \in \mathbb{N}$, natural numbers $c_1, \dots, c_m$ and a Boolean word
$w = (w_1, \dots, w_n)$, the sum over the positions $i \le \min(m, n)$ of $c_i$ when $w_i$ is
false, and of $N - c_i$ truncated at $0$ (so $0$ when $c_i > N$) when $w_i$ is true. Entries
beyond the shorter list are ignored. When $c_i \le N$, the $i$-th term is the number of the
$N$ tickets at which a column with $c_i$ true tickets differs from the constant reference
value $w_i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan uses finite seed spaces for sampling. The
reference-pattern costs of prescribed binary output stocks are defined here. -/
def bill (N : ℕ) (cs : List ℕ) (word : List Bool) : ℕ :=
  (List.zipWith (fun c b ↦ if b then N-c else c) cs word).sum

private def side (N : ℕ) (cs : List ℕ) (b : Bool) :=
  if b then (bounds N cs).2 else (bounds N cs).1

private theorem cuts (N : ℕ) (cs : List ℕ) (b : Bool) (t : ℕ) (lim : t ≤ N) :
    t≤side N cs b ↔ ∀ w : List Bool,w.length=cs.length → w.foldr Bool.xor false=b → t≤bill N cs
        w := by
  induction cs generalizing b t with
  | nil =>
    constructor
    · intro h w eq p; have v : w=[] := List.length_eq_zero_iff.mp eq; subst w; simp at p
      subst b; simpa [bill,side,bounds] using h
    · intro all; cases b with
      | false => simpa [side,bounds,bill] using all [] rfl rfl
      | true => simpa [side,bounds] using lim
  | cons c cs ih =>
    have update : side N (c::cs) b=min (side N cs b+c) (side N cs (!b)+(N-c)) := by
      cases b <;> simp [side,bounds]
    rw [update,le_min_iff]; constructor
    · rintro ⟨l,r⟩ w eq same; cases w with
      | nil => simp at eq
      | cons x w =>
        have len : w.length=cs.length := by simpa using eq
        cases x with
        | false =>
          have h := (ih b (t-c) (by omega)).1 (by omega) w len (by simpa using same)
          change t≤c+bill N cs w; omega
        | true =>
          have flip : w.foldr Bool.xor false = !b := by cases b <;> simpa using same
          have h := (ih (!b) (t-(N-c)) (by omega)).1 (by omega) w len flip
          change t≤(N-c)+bill N cs w; omega
    · intro all; constructor
      · have h : t-c≤side N cs b := by
          apply (ih b _ (by omega)).2; intro w len eq
          have v := all (false::w) (by simpa using len) (by simpa using eq)
          change t≤c+bill N cs w at v; omega
        omega
      · have h : t-(N-c)≤side N cs (!b) := by
          apply (ih (!b) _ (by omega)).2; intro w len eq
          have v := all (true::w) (by simpa using len) (by simp [eq])
          change t≤(N-c)+bill N cs w at v; omega
        omega

private theorem scale (N k : ℕ) (cs : List ℕ) :
    bounds (k*N) (cs.map (k*·))=(k*(bounds N cs).1,k*(bounds N cs).2) := by
  induction cs with
  | nil => simp [bounds]
  | cons c cs ih =>
    simp only [List.map_cons,bounds,ih,←Nat.mul_sub,←Nat.mul_add,min_mul_mul_left]

/-- **Exact replication multipliers for a named odd-parity ticket set.**
An integer bank prescribes how many of its $N$ tickets are marked in each binary column.
After multiplying the bank and all stocks by any positive integer $k$, name *any* set
of $kt$ tickets that must have odd row parity; all remaining tickets must be even.
The arrangement exists exactly under two tests. First, for every Boolean reference word
with one bit per column, the mismatch bill `bill N cs w` must be at least $t$ when the word
has an even number of true bits, and at least $N-t$ when it has an odd number, computed before
replication. Second, either $k$ is even or the unscaled odd quota has the parity of the
sum of the stocks. Thus an insufficient mismatch budget cannot be fixed by replication,
whereas a pure congruence obstruction is removed by doubling. All witnesses use whole
tickets and the specified names, not arbitrary fractional couplings or a larger bank.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines sampling procedures on finite uniform seed sets.
The common-denominator realization criterion and the effect of replication on the parity
obstruction are local. -/
theorem multipliers (N t : ℕ) (cs : List ℕ) (stock : ∀ c ∈ cs, c ≤ N) (tn : t ≤ N)
    (k : ℕ) (kp : 0 < k) (F : Finset (Fin (k * N))) (size : F.card = k * t) :
    (∃ bank : List (Finset (Fin (k*N))),bank.map card=cs.map (k*·) ∧ bank.foldr (· ∆ ·) ∅=F) ↔
      (k%2=0 ∨ t%2=cs.sum%2) ∧ ∀ w : List Bool,w.length=cs.length →
        (if w.foldr Bool.xor false then N-t else t)≤bill N cs w := by
  have sk : ∀ v∈cs.map (k*·),v≤k*N := by
    intro v hv; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv; exact Nat.mul_le_mul_left k (stock c hc)
  have sum : (cs.map (k*·)).sum=k*cs.sum := by
    induction cs with
    | nil => simp
    | cons c cs ih => simp_all [Nat.mul_add]
  change actual (cs.map (k*·)) F ↔ _
  rw [build _ _ sk,size,sum,scale]; simp only [←Nat.mul_add,Nat.mul_le_mul_left_iff kp]
  have par : (k*t)%2=(k*cs.sum)%2 ↔ k%2=0 ∨ t%2=cs.sum%2 := by
    rw [Nat.mul_mod,Nat.mul_mod k cs.sum]; have a:=Nat.mod_lt k (by decide : 0<2)
    have b:=Nat.mod_lt t (by decide : 0<2); have c:=Nat.mod_lt cs.sum (by decide : 0<2)
    interval_cases k%2 <;> simp_all
  rw [par]; apply and_congr_right; intro _
  change t≤side N cs false ∧ N≤t+side N cs true ↔ _
  constructor
  · rintro ⟨lo,hi⟩ w len; cases eq : w.foldr Bool.xor false with
    | false => exact (cuts N cs false t tn).1 lo w len eq
    | true => exact (cuts N cs true (N-t) (by omega)).1 (by omega) w len eq
  · intro test; constructor
    · apply (cuts N cs false t tn).2; intro w len eq; simpa [eq] using test w len
    · have h : N-t≤side N cs true := by
        apply (cuts N cs true (N-t) (by omega)).2; intro w len eq; simpa [eq] using test w len
      omega

end MathlibExt.Probability.IntegralParityPanel
