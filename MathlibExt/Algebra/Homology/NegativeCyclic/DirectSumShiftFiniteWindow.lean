/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftMixedWeights
public import Mathlib.Data.Fin.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Literal finite windows of the direct-sum mixed differential

For a commutative ring $k$, let $V=\mathbb N\to_0k$ and let
$s(e_j)=e_{j+1}$. The length-$N$ window has lower term $V^{N+1}$,
upper term $V^N$, and differential
$\partial_N(x)_i=sx_{i+1}-x_i$ for $0\le i<N$.
This is the coordinate differential of the original mixed weights at
negative-cyclic degrees $-1$ and $0$.

A recursive section with terminal coordinate zero proves that every finite
window differential is surjective. A vector in its kernel is uniquely
specified by its last coordinate: $x_i=s^{N-i}x_N$. Truncating a kernel
vector from length $N+1$ to length $N$ sends its last coordinate to
$sx_{N+1}$. The inverse homology diagram therefore has the original
non-surjective shift as its successor bond.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Original finite lower term.**

The lower term of the length-$N$ window is the finite product
$V^{N+1}$, with coordinates $0,\ldots,N$ in their original order.

Source: derived here. -/
abbrev directSumShiftWindowLower (N : ℕ) := Fin (N + 1) → ℕ →₀ k

/-- **Original finite upper term.**

The upper term of the length-$N$ window is $V^N$. Its coordinate $i$
corresponds to the original positive weight $i+1$; there is no upper
coordinate for weight zero.

Source: derived here. -/
abbrev directSumShiftWindowUpper (N : ℕ) := Fin N → ℕ →₀ k

/-- **Literal finite-window differential with the original mixed sign.**

The linear differential is $\partial_N(x)_i=sx_{i+1}-x_i$.
The shift term is the internal differential at weight $i+1$, and the
minus sign is the original mixed map from weight $i$.

Source: derived here. -/
def directSumShiftWindowDifferential (N : ℕ) :
    directSumShiftWindowLower k N →ₗ[k] directSumShiftWindowUpper k N where
  toFun x i := directSumCoefficientShift k (x i.succ) - x i.castSucc
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, map_smul, smul_sub, RingHom.id_apply]

/-- **Original component of the finite-window differential.**

For every $i<N$, the actual differential retains the adjacent original
coordinates: $(\partial_Nx)_i=sx_{i+1}-x_i$.

Source: derived here. -/
@[simp]
theorem directSumShiftWindowDifferential_apply (N : ℕ)
    (x : directSumShiftWindowLower k N) (i : Fin N) :
    directSumShiftWindowDifferential k N x i =
      directSumCoefficientShift k (x i.succ) - x i.castSucc := rfl

/-- **Recursive original lift of a finite upper vector.**

For $y\in V^N$, set the terminal lower coordinate to zero and solve
$x_i=sx_{i+1}-y_i$ backwards. This specifies an actual finite lower
vector without choosing a preimage under the shift.

Source: derived here. -/
def directSumShiftWindowSection :
    ∀ N : ℕ, directSumShiftWindowUpper k N → directSumShiftWindowLower k N
  | 0, _ => fun _ => 0
  | N + 1, y =>
      let z := directSumShiftWindowSection N (fun i => y i.succ)
      fun i => if h : i.val = 0 then
        directSumCoefficientShift k (z ⟨0, Nat.zero_lt_succ N⟩) -
          y ⟨0, Nat.zero_lt_succ N⟩
      else z ⟨i.val - 1, by omega⟩

/-- **Actual right-inverse law for the finite differential.**

The recursive section satisfies $\partial_N\sigma_N(y)=y$ in every
finite window. Thus surjectivity is earned from the original finite maps,
with no infinite-product exactness or shift-surjectivity premise.

Source: derived here. -/
theorem directSumShiftWindowSection_rightInverse (N : ℕ)
    (y : directSumShiftWindowUpper k N) :
    directSumShiftWindowDifferential k N (directSumShiftWindowSection k N y) = y := by
  induction N with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ N ih =>
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hi
        subst i
        simp [directSumShiftWindowDifferential, directSumShiftWindowSection]
      · let j : Fin N := ⟨i.val - 1, by omega⟩
        have hj : j.succ = i := by
          apply Fin.ext
          dsimp [j]
          omega
        have h := congrFun (ih (fun t => y t.succ)) j
        change directSumCoefficientShift k
            (directSumShiftWindowSection k N (fun t => y t.succ) j.succ) -
          directSumShiftWindowSection k N (fun t => y t.succ) j.castSucc = y j.succ at h
        simpa [directSumShiftWindowDifferential, directSumShiftWindowSection,
          j, hi, hj] using h

/-- **Surjectivity of every original finite-window differential.**

For all $N$, every upper vector has the explicit lower preimage
$\sigma_N(y)$. This includes the empty upper term at $N=0$.

Source: derived here. -/
theorem directSumShiftWindowDifferential_surjective (N : ℕ) :
    Function.Surjective (directSumShiftWindowDifferential k N) := by
  intro y
  exact ⟨directSumShiftWindowSection k N y,
    directSumShiftWindowSection_rightInverse k N y⟩

/-- **Original finite-window cycle relation.**

A lower vector $x$ is a cycle precisely when
$sx_{i+1}=x_i$ for each $i<N$. This is the literal kernel of the
finite-window differential.

Source: derived here. -/
theorem directSumShiftWindowDifferential_eq_zero_iff (N : ℕ)
    (x : directSumShiftWindowLower k N) :
    directSumShiftWindowDifferential k N x = 0 ↔
      ∀ i : Fin N, directSumCoefficientShift k (x i.succ) = x i.castSucc := by
  constructor
  · intro h i
    have hi := congrFun h i
    exact sub_eq_zero.mp hi
  · intro h
    funext i
    exact sub_eq_zero.mpr (h i)

/-- **Original lower truncation between adjacent finite windows.**

The map $V^{N+2}\to V^{N+1}$ discards only the last coordinate.
Every remaining coordinate retains its original index.

Source: derived here. -/
def directSumShiftWindowLowerDrop (N : ℕ) :
    directSumShiftWindowLower k (N + 1) →ₗ[k] directSumShiftWindowLower k N where
  toFun x i := x i.castSucc
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl

/-- **Original upper truncation between adjacent finite windows.**

The map $V^{N+1}\to V^N$ discards only the last upper coordinate.
It is the upper part of the same finite-window cutoff.

Source: derived here. -/
def directSumShiftWindowUpperDrop (N : ℕ) :
    directSumShiftWindowUpper k (N + 1) →ₗ[k] directSumShiftWindowUpper k N where
  toFun y i := y i.castSucc
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl

/-- **Original differential square for finite-window truncation.**

The actual cutoff maps commute with the literal differential:
$\partial_N\operatorname{drop}=\operatorname{drop}\partial_{N+1}$.
No coordinate permutation or changed mixed sign enters the square.

Source: derived here. -/
theorem directSumShiftWindowDifferential_drop (N : ℕ)
    (x : directSumShiftWindowLower k (N + 1)) :
    directSumShiftWindowDifferential k N (directSumShiftWindowLowerDrop k N x) =
      directSumShiftWindowUpperDrop k N
        (directSumShiftWindowDifferential k (N + 1) x) := by
  funext i
  rfl

/-- **Actual terminal-coordinate shift of a truncated cycle.**

If $x\in V^{N+2}$ is a cycle in the length-$N+1$ window, then the last
coordinate of its truncated vector is $sx_{N+1}$. The original bond on
terminal cycle coordinates is therefore the same shift $s$.

Source: derived here. -/
theorem directSumShiftWindowCycle_drop_last (N : ℕ)
    (x : directSumShiftWindowLower k (N + 1))
    (hx : directSumShiftWindowDifferential k (N + 1) x = 0) :
    directSumShiftWindowLowerDrop k N x ⟨N, Nat.lt_succ_self N⟩ =
      directSumCoefficientShift k (x ⟨N + 1, Nat.lt_succ_self (N + 1)⟩) := by
  have h := (directSumShiftWindowDifferential_eq_zero_iff k (N + 1) x).1 hx
    ⟨N, Nat.lt_succ_self N⟩
  exact h.symm

/-- **Original cycle generated by its terminal coordinate.**

For $v\in V$, the length-$N$ cycle has terminal coordinate $v$ and
satisfies $x_i=sx_{i+1}$ recursively. This constructs all its original
coordinates using the shift, with no inverse of the shift.

Source: derived here. -/
def directSumShiftWindowCycle : ∀ N : ℕ, (ℕ →₀ k) → directSumShiftWindowLower k N
  | 0, v => fun _ => v
  | N + 1, v =>
      let z := directSumShiftWindowCycle N v
      fun i => if h : i.val = 0 then
        directSumCoefficientShift k (z ⟨0, Nat.zero_lt_succ N⟩)
      else z ⟨i.val - 1, by omega⟩

/-- **Actual cycle law for the terminal-coordinate construction.**

For every $N$ and $v$, the recursively specified vector is in the
literal kernel: $\partial_Nx(v)=0$.

Source: derived here. -/
theorem directSumShiftWindowCycle_closed (N : ℕ) (v : ℕ →₀ k) :
    directSumShiftWindowDifferential k N (directSumShiftWindowCycle k N v) = 0 := by
  induction N with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ N ih =>
      apply (directSumShiftWindowDifferential_eq_zero_iff k (N + 1) _).2
      intro i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hi
        subst i
        simp [directSumShiftWindowCycle]
      · let j : Fin N := ⟨i.val - 1, by omega⟩
        have hj : j.succ = i := by
          apply Fin.ext
          dsimp [j]
          omega
        have h := (directSumShiftWindowDifferential_eq_zero_iff k N _).1 ih j
        simpa [directSumShiftWindowCycle, j, hi, hj] using h

/-- **Original terminal coordinate of the recursively generated cycle.**

The last coordinate of the actual length-$N$ cycle is its input $v$.
Thus the cycle construction loses no original coefficient information.

Source: derived here. -/
theorem directSumShiftWindowCycle_last (N : ℕ) (v : ℕ →₀ k) :
    directSumShiftWindowCycle k N v ⟨N, Nat.lt_succ_self N⟩ = v := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simpa [directSumShiftWindowCycle] using ih

/-- **Uniqueness of an original finite cycle from its terminal coordinate.**

For $x\in V^{N+1}$ with $\partial_Nx=0$, the original recursion gives
$x=x(x_N)$. This identifies the actual kernel with $V$ and proves that
no additional finite-window cycle classes are present.

Source: derived here. -/
theorem directSumShiftWindowCycle_reconstruct (N : ℕ)
    (x : directSumShiftWindowLower k N)
    (hx : directSumShiftWindowDifferential k N x = 0) :
    directSumShiftWindowCycle k N (x ⟨N, Nat.lt_succ_self N⟩) = x := by
  induction N with
  | zero =>
      funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := by
        apply Fin.ext
        omega
      subst i
      rfl
  | succ N ih =>
      let z : directSumShiftWindowLower k N := fun i => x i.succ
      have hz : directSumShiftWindowDifferential k N z = 0 := by
        apply (directSumShiftWindowDifferential_eq_zero_iff k N z).2
        intro i
        exact (directSumShiftWindowDifferential_eq_zero_iff k (N + 1) x).1 hx i.succ
      have hrec := ih z hz
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, Nat.zero_lt_succ (N + 1)⟩ := Fin.ext hi
        subst i
        have hhead := (directSumShiftWindowDifferential_eq_zero_iff k (N + 1) x).1 hx
          ⟨0, Nat.zero_lt_succ N⟩
        have hfirst := congrFun hrec ⟨0, Nat.zero_lt_succ N⟩
        simpa [directSumShiftWindowCycle, z, hfirst] using hhead
      · let j : Fin (N + 1) := ⟨i.val - 1, by omega⟩
        have hj : j.succ = i := by
          apply Fin.ext
          dsimp [j]
          omega
        have hjrec := congrFun hrec j
        simpa [directSumShiftWindowCycle, z, j, hi, hj] using hjrec

/-- **Terminal-coordinate equivalence of the actual finite-window kernel.**

The kernel $\ker\partial_N$ is in bijection with $V$: the forward map
reads the last original coordinate and the inverse is the actual recursive
cycle construction. Both inverse laws have been proved on these same maps.

Source: derived here. -/
def directSumShiftWindowKernelEquiv (N : ℕ) :
    LinearMap.ker (directSumShiftWindowDifferential k N) ≃ (ℕ →₀ k) where
  toFun x := x.val ⟨N, Nat.lt_succ_self N⟩
  invFun v := ⟨directSumShiftWindowCycle k N v,
    directSumShiftWindowCycle_closed k N v⟩
  left_inv x := by
    apply Subtype.ext
    exact directSumShiftWindowCycle_reconstruct k N x.val x.property
  right_inv := directSumShiftWindowCycle_last k N

/-- **Original shift law on terminal coordinates of adjacent kernels.**

The cutoff $\ker\partial_{N+1}\to\ker\partial_N$, read through the
terminal-coordinate equivalences, is precisely $s:V\to V$. The
non-surjectivity of the shift is retained by these actual finite maps.

Source: derived here. -/
theorem directSumShiftWindowCycle_drop (N : ℕ) (v : ℕ →₀ k) :
    directSumShiftWindowLowerDrop k N (directSumShiftWindowCycle k (N + 1) v) =
      directSumShiftWindowCycle k N (directSumCoefficientShift k v) := by
  have hclosed := directSumShiftWindowCycle_closed k (N + 1) v
  have hdrop : directSumShiftWindowDifferential k N
      (directSumShiftWindowLowerDrop k N (directSumShiftWindowCycle k (N + 1) v)) = 0 := by
    rw [directSumShiftWindowDifferential_drop, hclosed]
    rfl
  have hlast := directSumShiftWindowCycle_drop_last k N
    (directSumShiftWindowCycle k (N + 1) v) hclosed
  rw [directSumShiftWindowCycle_last] at hlast
  have hrec := directSumShiftWindowCycle_reconstruct k N _ hdrop
  rw [hlast] at hrec
  exact hrec.symm

end CochainComplex.NegativeCyclic
