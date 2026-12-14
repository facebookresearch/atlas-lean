/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic

/-! # Reversible tests with uncalibrated output names -/

@[expose] public section
namespace OrbitDiagnostics

/-- **A word acts as one reversible state transition.**
The letters are named instructions, each a permutation on the joint configuration space.
The leftmost instruction is performed first. An empty word has no effect.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic word runs. The reversible experiment is local. Defined here. -/
def action {A S : Type*} (T : A → Equiv.Perm S) : List A → Equiv.Perm S
  | [] => 1
  | a::w => action T w * T a

/-- **A sampled run reads the current state after each consecutive word segment.**
Starting from the supplied joint configuration, apply each segment and sample once there.
The next segment starts at that very state; there is no intervening reset. An empty segment
is a read without motion. The first component is the final state and the second the ordered
list of observations before applying a particular device's output map.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite runs. The segmented probe convention is local. Defined here. -/
def trace {A S : Type*} (T : A → Equiv.Perm S) (s : S) : List (List A) → S × List S
  | [] => (s,[])
  | v::rest => let q := action T v s; let r := trace T q rest; (r.1,q::r.2)
private theorem cat {A S : Type*} (T : A → Equiv.Perm S) (p q : List A) :
    action T (p++q) = action T q * action T p := by
  induction p with
  | nil => simp [action]
  | cons a p ih => simp [action,ih,mul_assoc]
private theorem concat {A S : Type*} (T : A → Equiv.Perm S) (s : S) (v w : List (List A)) :
    trace T s (v++w) = let t := trace T s v; let u := trace T t.1 w; (u.1,t.2++u.2) := by
  induction v generalizing s with
  | nil => simp [trace]
  | cons a v ih => simp [trace,ih]
private theorem back {A S : Type*} [Finite S] (T : A → Equiv.Perm S) (v : List A) :
    ∃ w, action T w * action T v = 1 := by
  classical
  let p := action T v
  have powers (n : ℕ) : ∃ w, action T w = p^n := by
    induction n with
    | zero => exact ⟨[],by simp [action]⟩
    | succ n ih => obtain ⟨w,h⟩ := ih; exact ⟨v++w,by rw [cat,h,pow_succ]⟩
  obtain ⟨w,h⟩ := powers (orderOf p-1)
  refine ⟨w,?_⟩; change action T w * p = 1; rw [h,←pow_succ]
  have pos := orderOf_pos p; rw [show orderOf p-1+1=orderOf p by omega,pow_orderOf_eq_one]
private theorem visits {A S : Type*} [Finite S] (T : A → Equiv.Perm S) (s : S) (F : List S)
    (has : ∀ x ∈ F, ∃ w, action T w s = x) :
    ∃ p, (trace T s p).1=s ∧ ∀ x ∈ F, x ∈ (trace T s p).2 := by
  induction F with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a F ih =>
    obtain ⟨w,hit⟩ := has a (by simp)
    obtain ⟨v,inv⟩ := back T w
    have ret : action T v a = s := by
      rw [←hit,←Equiv.Perm.mul_apply,inv,Equiv.Perm.one_apply]
    obtain ⟨p,closed,ls⟩ := ih (fun x m => has x (List.mem_cons_of_mem _ m))
    refine ⟨w::v::p,?_,?_⟩
    · simpa only [trace,hit,ret] using closed
    · intro x m; rcases List.mem_cons.mp m with rfl|q
      · simp [trace,hit]
      · simp only [trace,hit,ret,List.mem_cons]; exact Or.inr (Or.inr (ls x q))

/-- **A global calibration fits exactly when the reachable equality readings coincide.**
On a common domain of possible readings, two output maps take values in the same finite
palette. A single permutation of the entire palette sends the first map to the second on
that domain exactly when every pair of readings agrees in the first map if and only if it
agrees in the second. Both maps may leave colors unused.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite alphabets. The calibration test is local. Proved here. -/
theorem calibrate {X C : Type*} [Finite C] (f g : X → C) :
    (∃ p : Equiv.Perm C, ∀ x, p (f x) = g x) ↔ ∀ x y, (f x = f y ↔ g x = g y) := by
  classical
  constructor
  · rintro ⟨p,m⟩ x y; rw [←m,←m,p.injective.eq_iff]
  · intro kernel; let _ := Fintype.ofFinite C
    let F := Set.range f; let G := Set.range g
    let q := fun c : F => (⟨g c.property.choose,Set.mem_range_self _⟩ : G)
    have map (x : X) : (q ⟨f x,Set.mem_range_self _⟩).val = g x :=
      (kernel ..).mp (Set.mem_range_self (f:=f) x).choose_spec
    have onto : Function.Surjective q := by
      rintro ⟨c,x,rfl⟩; exact ⟨⟨f x,Set.mem_range_self _⟩,Subtype.ext (map x)⟩
    have inj : Function.Injective q := by
      rintro ⟨c,x,rfl⟩ ⟨d,y,rfl⟩ eq; have h := congrArg Subtype.val eq
      rw [map,map] at h; exact Subtype.ext ((kernel ..).mpr h)
    let e := Equiv.ofBijective q ⟨inj,onto⟩
    have size : Fintype.card ↥Fᶜ = Fintype.card ↥Gᶜ := by
      change Fintype.card {x // ¬x∈F} = Fintype.card {x // ¬x∈G}
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_congr e]
    let E := (Equiv.Set.compl e).symm (Fintype.equivOfCardEq size)
    exact ⟨E.val,fun x => (E.property (⟨f x,Set.mem_range_self _⟩ : F)).trans (map x)⟩

/-- **One closed diagnostic separates every incompatible pair despite bounded substitutions.**
On a finite joint configuration space, each named input acts reversibly. Fix the initial
configuration, a common output palette and any number of devices reading that configuration.
For any required disagreement count there is one sampled input experiment returning all
devices to their initial configuration. For each device pair, either one palette permutation
fits on every reachable configuration, or every permutation leaves at least the required
number of mismatches on this same physical experiment. In particular more than twice a
per-device corruption budget precludes any common corrupted report for an incompatible pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word runs. The closed robust calibration experiment is local. Proved here. -/
theorem diagnostic {A S I C : Type*} [Finite S] [DecidableEq C]
    (T : A → Equiv.Perm S) (s : S) (read : I → S → C) (budget : ℕ) :
    ∃ w : List (List A), (trace T s w).1 = s ∧ ∀ i j,
      (∃ q : Equiv.Perm C, ∀ u : List A, q (read i (action T u s)) = read j (action T u s)) ∨
      ∀ q : Equiv.Perm C, budget ≤ ((trace T s w).2.filter
        (fun v => decide (q (read i v) ≠ read j v))).length := by
  classical
  let _ := Fintype.ofFinite S
  let F := Finset.univ.filter (fun v => ∃ u, action T u s = v)
  obtain ⟨p,closed,all⟩ := visits T s F.toList (fun x m => (Finset.mem_filter.mp
    (Finset.mem_toList.mp m)).2)
  let tape := fun n => (List.replicate n p).flatten
  have repeated (n : ℕ) : trace T s (tape n) = (s,(List.replicate n (trace T s p).2).flatten) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [tape,List.replicate_succ,List.flatten_cons,concat,closed] at *
                   rw [ih]
  refine ⟨tape budget,by rw [repeated],?_⟩; intro i j; by_cases ok : ∃ q : Equiv.Perm C,
    ∀ u : List A, q (read i (action T u s)) = read j (action T u s)
  · exact Or.inl ok
  · right; intro q; push Not at ok; obtain ⟨u,diff⟩ := ok q
    have seen : action T u s ∈ (trace T s p).2 := all _ (Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,rfl⟩))
    let bad := fun v => decide (q (read i v) ≠ read j v)
    have good : 0 < ((trace T s p).2.filter bad).length := List.length_filter_pos_iff.mpr
      ⟨_,seen,by simpa only [bad,decide_eq_true_eq] using diff⟩
    rw [repeated]
    change budget ≤ ((List.replicate budget (trace T s p).2).flatten.filter bad).length
    induction budget with
    | zero => exact Nat.zero_le _
    | succ n ih => simp only [List.replicate_succ,List.flatten_cons,List.filter_append,
                     List.length_append]; omega

end OrbitDiagnostics
