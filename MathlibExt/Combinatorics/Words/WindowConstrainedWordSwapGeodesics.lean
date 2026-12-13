/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Shortest transposition scripts subject to individual position intervals -/

@[expose] public section
namespace WindowSwap
open Finset Equiv Equiv.Perm MetaMathlibExt

/-- **Every placement in a swap script respects each token's permitted slots.**
Each token has a distinct name, its destination slot in the final word. A permutation maps
current slots to their resident token names. A step exchanges two distinct slots and is
charged one, regardless of their distance. The final placement is the identity. The slot
menu of a token may be arbitrary here, and the initial and final placements must also be legal.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed word positions. The point-swap script is local. Defined here. -/
inductive Script {I : Type*} [DecidableEq I] (menu : I → I → Prop) : Perm I → ℕ → Prop
  | done (ok : ∀ s, menu s s) : Script menu 1 0
  | step {p : Perm I} {k : ℕ} (a b : I) (different : a ≠ b) (ok : ∀ s, menu (p s) s)
      (rest : Script menu (p * swap a b) k) : Script menu p (k + 1)

private theorem trace {I : Type*} [DecidableEq I] {menu : I → I → Prop} {p k}
    (s : Script menu p k) : ∃ w : List (Perm I), w.prod = p ∧ w.length = k ∧ ∀ t ∈ w, t.IsSwap := by
  induction s with
  | done => exact ⟨[],rfl,rfl,by simp⟩
  | @step p k a b ne _ _ ih =>
    obtain ⟨w,prod,len,all⟩:=ih
    refine ⟨w++[swap a b],?_,by simp [len],?_⟩
    · simp [prod,mul_assoc]
    · intro t ht; rcases List.mem_append.mp ht with h|h
      · exact all _ h
      · obtain rfl:=List.mem_singleton.mp h; exact ⟨a,b,ne,rfl⟩

private theorem lower {I : Type*} [Fintype I] [DecidableEq I] {menu : I → I → Prop} {p k}
    (s : Script menu p k) : Fintype.card I - cycleQuotientCount p ≤ k := by
  obtain ⟨w,rfl,rfl,all⟩:=trace s; exact card_sub_cycleQuotientCount_le_length all

private theorem bridge {I : Type*} [Finite I] [LinearOrder I] (p : Perm I) (non : p ≠ 1) :
    ∃ a b, a < b ∧ p b ≤ a ∧ b ≤ p a ∧ p.SameCycle a b := by
  classical
  let _ := Fintype.ofFinite I
  have moved : ∃ w, p w ≠ w := by by_contra! no; exact non (Perm.ext no)
  obtain ⟨w,pw⟩:=moved; let S:=univ.filter (p.SameCycle w); have has : S.Nonempty :=
    ⟨w,mem_filter.mpr ⟨mem_univ _,SameCycle.refl ..⟩⟩
  let m:=S.min' has; have wm : p.SameCycle w m := (mem_filter.mp (min'_mem S has)).2
  let b:=p.symm m; have pb : p b = m := p.apply_symm_apply _
  have mb : p.SameCycle m b := sameCycle_apply_right.mp (pb ▸ SameCycle.refl p m)
  have sm (a : I) (v : p.SameCycle m a) : m ≤ a :=
    min'_le S _ (mem_filter.mpr ⟨mem_univ _,wm.trans v⟩)
  have small : m < b := lt_of_le_of_ne (sm b mb)
    (fun e => pw (wm.apply_eq_self_iff.mpr (by rwa [←e] at pb)))
  let f:=fun i : ℕ => (p ^ i) m
  have hit : ∃ i, b ≤ f i := by obtain ⟨i,eq⟩:=mb.exists_nat_pow_eq; exact ⟨i,eq.ge⟩
  let k:=Nat.find hit
  have zero : k ≠ 0 := by
    intro eq; have z:=Nat.find_spec hit; change b ≤ f k at z; rw [eq] at z
    exact small.not_ge z
  let a:=f (k - 1)
  have before : a < b := lt_of_not_ge (Nat.find_min hit (show k - 1 < k by omega))
  have ma : p.SameCycle m a := sameCycle_pow_right.mpr (SameCycle.refl p m)
  have advance : p a = f k := by
    change p ((p ^ (k - 1)) m) = (p ^ k) m
    conv_rhs => rw [←Nat.sub_add_cancel (show 1 ≤ k by omega),pow_succ']
    rfl
  exact ⟨a,b,before,pb ▸ sm a ma,advance ▸ Nat.find_spec hit,ma.symm.trans mb⟩

private theorem build {I : Type*} [Fintype I] [LinearOrder I] (menu : I → I → Prop)
    (interval : ∀ t a b c, a ≤ b → b ≤ c → menu t a → menu t c → menu t b)
    (final : ∀ i, menu i i) (p : Perm I) (ok : ∀ s, menu (p s) s) :
    Script menu p (Fintype.card I - cycleQuotientCount p) := by
  generalize eq : Fintype.card I - cycleQuotientCount p = k
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    by_cases id : p = 1
    · subst p; rw [cycleQuotientCount_one,Nat.sub_self] at eq; subst k; exact .done final
    obtain ⟨a,b,lt,lo,hi,cycle⟩:=bridge p id
    let q:=p * swap a b
    have allowed x : menu (q x) x := by
      by_cases ha : x = a
      · subst x; simpa [q] using interval (p b) _ _ _ lo lt.le (final _) (ok b)
      by_cases hb : x = b
      · subst x; simpa [q] using interval (p a) _ _ _ lt.le hi (ok a) (final _)
      simpa [q,swap_apply_of_ne_of_ne ha hb] using ok x
    have rises : cycleQuotientCount q = cycleQuotientCount p + 1 :=
      cycleQuotientCount_mul_swap_of_sameCycle lt.ne cycle
    have cap:=cycleQuotientCount_le_card q
    have e : k = (Fintype.card I - cycleQuotientCount q) + 1 := by omega
    have sub:=ih (Fintype.card I - cycleQuotientCount q) (by omega) q allowed rfl
    rw [e]; exact .step a b lt.ne ok sub

/-- **Individual windows preserve shortest swap routes between legal words.**
A finite linearly ordered roster is filled by distinct tokens named by their destination slots.
Each token may occupy any slot in its own order-convex menu. Both the initial permutation
and the identity destination are legal for every token. The minimum number of arbitrary
point exchanges that keep every intermediate placement legal is the number of slots minus
the number of cycles of the initial slot-to-destination permutation, counting fixed points.
It is also the unrestricted minimum. No common intersection of the windows is required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed positions. The interval-constrained attaining script is local. Proved here. -/
theorem geodesic {I : Type*} [Fintype I] [LinearOrder I] (menu : I → I → Prop)
    (interval : ∀ t a b c, a ≤ b → b ≤ c → menu t a → menu t c → menu t b)
    (dest : ∀ i, menu i i) (p : Perm I) (start : ∀ s, menu (p s) s) :
    IsLeast {k | Script menu p k} (Fintype.card I - cycleQuotientCount p) :=
  ⟨build menu interval dest p start,fun _ s => lower s⟩


/-- **A posted exchange list fixes the actual pairs of slots, not only the number of steps.**
Each pair lists the smaller slot first. The exchange acts on the resident token names. Every
intermediate word and the initial word must respect the supplied token menus, and the last
word is required to be the identity placement with all destinations allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered word slots. The posted physical route is local. Defined here. -/
def follows {I : Type*} [LinearOrder I] (menu : I → I → Prop) (p : Perm I) : List (I × I) → Prop
  | [] => p=1 ∧ ∀ s, menu (p s) s
  | (a,b)::w => a<b ∧ (∀ s, menu (p s) s) ∧ follows menu (p*swap a b) w

private def load {I : Type*} [Fintype I] [LinearOrder I] (p : Perm I) (c : I) : ℕ :=
  ∑ x, if x ≤ c ∧ c < p x then 1 else 0

private theorem shift {I : Type*} [Fintype I] [LinearOrder I] (p : Perm I) (a b c : I)
    (ab : a < b) (lo : p b ≤ a) (hi : b ≤ p a) :
    load p c = load (p*swap a b) c + if a ≤ c ∧ c < b then 1 else 0 := by
  classical
  let f:=fun (q : Perm I) x => if x ≤ c ∧ c < q x then 1 else (0 : ℕ)
  let U:=((univ : Finset I).erase a).erase b
  have split (q : Perm I) : load q c = (∑ x ∈ U, f q x)+f q b+f q a := by
    unfold load; change univ.sum (f q)=_; rw [←sum_erase_add _ _ (mem_univ a)]
    rw [←sum_erase_add _ _ (mem_erase.mpr ⟨ab.ne.symm,mem_univ b⟩)]
  have same : (∑ x ∈ U, f p x)=∑ x ∈ U, f (p*swap a b) x := by
    apply sum_congr rfl; intro x hx; have t:=mem_erase.mp hx; have u:=mem_erase.mp t.2
    simp [f,swap_apply_of_ne_of_ne u.1 t.1]
  rw [split,split,same]; simp only [f,Perm.mul_apply,swap_apply_left,swap_apply_right]
  by_cases l : c<a
  · simp [l.not_ge,(lt_trans l ab).not_ge]
  by_cases r : c<b
  · simp [le_of_not_gt l,r,r.not_ge,not_lt_of_ge (lo.trans (le_of_not_gt l)),lt_of_lt_of_le r hi]
  · have cb:=le_of_not_gt r
    simp [cb,ab.le.trans cb,not_lt_of_ge cb,not_lt_of_ge (lo.trans (ab.le.trans cb))]

private theorem construct {I : Type*} [Fintype I] [LinearOrder I] (p : Perm I) :
    ∃ w : List (I × I), w.length = Fintype.card I-cycleQuotientCount p ∧
      (∀ c, w.countP (fun e => decide (e.1 ≤ c ∧ c < e.2)) = load p c) ∧
      ∀ menu : I → I → Prop, (∀ t a b c, a ≤ b → b ≤ c → menu t a → menu t c → menu t b) →
        (∀ i, menu i i) → (∀ s, menu (p s) s) → follows menu p w := by
  generalize e : Fintype.card I-cycleQuotientCount p = k
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    by_cases id : p=1
    · subst p; rw [cycleQuotientCount_one,Nat.sub_self] at e
      refine ⟨[],e,fun c => ?_,fun _ _ _ start => ⟨rfl,start⟩⟩
      simp [load,show ∀ x : I, ¬(x ≤ c ∧ c < x) by intro x h; exact h.2.not_ge h.1]
    obtain ⟨a,b,ab,lo,hi,cy⟩:=bridge p id; let q:=p*swap a b
    have rises : cycleQuotientCount q = cycleQuotientCount p + 1 :=
      cycleQuotientCount_mul_swap_of_sameCycle ab.ne cy
    have cap:=cycleQuotientCount_le_card q
    have bill : k = Fintype.card I - cycleQuotientCount q + 1 := by omega
    obtain ⟨w,len,cuts,legal⟩:=ih (Fintype.card I-cycleQuotientCount q) (by omega) q rfl
    refine ⟨(a,b)::w,by simp [len,bill],?_,?_⟩
    · intro c; rw [List.countP_cons,cuts,shift p a b c ab lo hi]; simp [q]
    · intro menu interval dest start; refine ⟨ab,start,legal menu interval dest ?_⟩; intro x
      by_cases xa : x=a
      · subst x; simpa [q] using interval (p b) _ _ _ lo ab.le (dest _) (start b)
      by_cases xb : x=b
      · subst x; simpa [q] using interval (p a) _ _ _ ab.le hi (start a) (dest _)
      simpa [q,swap_apply_of_ne_of_ne xa xb] using start x

/-- **One shortest script meets every cut bound under every compatible window menu.**
On a finite linearly ordered roster of distinct tokens fix the initial permutation and name
each token by its destination. There is a single list of point exchanges independent of any
window information. It works for every family of individual order-convex menus admitting both
ends. Its length is the number of slots less the number of cycles, including fixed points.
At each cut after a named slot its crossing exchanges number exactly the tokens initially
on the left whose destinations are on the right. Thus no cut pays for a redundant crossing;
even prices attached to individual cuts need not be known when choosing the script.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered positions. The common route and sharp cut traffic are local. Proved here. -/
theorem posted {I : Type*} [Fintype I] [LinearOrder I] (p : Perm I) :
    ∃ w : List (I × I), w.length = Fintype.card I-cycleQuotientCount p ∧
      (∀ c, w.countP (fun e => decide (e.1 ≤ c ∧ c < e.2)) =
        (univ.filter (fun x => x ≤ c ∧ c < p x)).card) ∧
      ∀ menu : I → I → Prop, (∀ t a b c, a ≤ b → b ≤ c → menu t a → menu t c → menu t b) →
        (∀ i, menu i i) → (∀ s, menu (p s) s) → follows menu p w := by
  simpa only [load,sum_boole,Nat.cast_id] using construct p

end WindowSwap
