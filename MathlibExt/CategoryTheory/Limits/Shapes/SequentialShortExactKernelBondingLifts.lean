/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Tactic

/-!
# Actual short-exact diagram lifts from surjective kernel bonding maps

Let $0\to K\xrightarrow{i}M\xrightarrow{p}I\to0$ be a short exact diagram of
$R$-module towers on $\mathbb N^{\mathrm{op}}$. A compatible family $x_r\in I_r$
has pointwise lifts. The bonding error of any next pointwise lift lies in the
actual kernel image $i_r(K_r)$. If the original bonding map $K_{r+1}\to K_r$ is
surjective, lift that error and subtract its image from the next lift. This
retains $x_{r+1}$ and gives exact compatibility with the preceding middle term.
Natural-number recursion constructs compatible middle lifts of every $x_r$.

The condition is on the actual kernel bonding maps. It is not an assumption
that the map on limits is surjective, and it does not follow merely from
termwise sections in an unrelated cochain tower.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

variable {R : Type*} [Ring R]

/-- **The actual consecutive tower arrow.** For $r\in\mathbb N$, let
$\rho_r:(r+1)\to r$ be the unique arrow in $\mathbb N^{\mathrm{op}}$ corresponding
to the original inequality $r\le r+1$.

Source: derived here. -/
def originalSequentialBondArrow (r : ℕ) :
    (r + 1 : OrderDual ℕ) ⟶ (r : OrderDual ℕ) := homOfLE (Nat.le_succ r)

variable (S : ShortComplex (OrderDual ℕ ⥤ ModuleCat R)) (hS : S.ShortExact)

local instance originalShortExact_f_mono : Mono S.f := hS.mono_f
local instance originalShortExact_g_epi : Epi S.g := hS.epi_g

local notation "ρ" X r => X.map (originalSequentialBondArrow r)
local notation "ev" r => (evaluation (OrderDual ℕ) (ModuleCat R)).obj (r : OrderDual ℕ)

/-- **An actual finite bonding error has a kernel primitive.** Let $R$ be a
ring and $S=(0\to K\xrightarrow{i}M\xrightarrow{p}I\to0)$ an actual short exact
module tower, with consecutive maps $\rho_K,\rho_M,\rho_I$. For
$m\in M_{r+1}$ and $z\in M_r$, assume $\rho_I(p_{r+1}m)=p_rz$. Then
$\exists k\in K_r,\ i_rk=\rho_Mm-z$.

Source: derived here. -/
lemma originalSequentialBondingError_kernelPrimitive (r : ℕ)
    (m : S.X₂.obj (r + 1 : OrderDual ℕ)) (z : S.X₂.obj (r : OrderDual ℕ))
    (hcompat : (ρ S.X₃ r) ((S.g.app (r + 1 : OrderDual ℕ)) m) =
      (S.g.app (r : OrderDual ℕ)) z) :
    ∃ k : S.X₁.obj (r : OrderDual ℕ),
      (S.f.app (r : OrderDual ℕ)) k = (ρ S.X₂ r) m - z := by
  have hs := hS.map (ev r)
  have he : LinearMap.range (S.f.app (r : OrderDual ℕ)).hom =
      LinearMap.ker (S.g.app (r : OrderDual ℕ)).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker (S.map (ev r))).1 hs.exact
  have hn := congrArg
    (fun f : S.X₂.obj (r + 1 : OrderDual ℕ) ⟶ S.X₃.obj (r : OrderDual ℕ) => f.hom m)
    (S.g.naturality (originalSequentialBondArrow r))
  change (S.g.app (r : OrderDual ℕ)) ((ρ S.X₂ r) m) =
    (ρ S.X₃ r) ((S.g.app (r + 1 : OrderDual ℕ)) m) at hn
  have hk : (ρ S.X₂ r) m - z ∈ LinearMap.ker (S.g.app (r : OrderDual ℕ)).hom := by
    rw [LinearMap.mem_ker, map_sub]
    change (S.g.app (r : OrderDual ℕ)) ((ρ S.X₂ r) m) -
      (S.g.app (r : OrderDual ℕ)) z = 0
    rw [hn, hcompat, sub_self]
  rw [← he] at hk
  exact hk

/-- **Lifting an actual kernel error corrects the next representative.** Let
$R$ be a ring and $S=(0\to K\xrightarrow{i}M\xrightarrow{p}I\to0)$ an actual
short exact module tower, with consecutive maps $\rho_K,\rho_M,\rho_I$. For
$x\in I_{r+1}$, $y\in I_r$ and $z\in M_r$, assume $\rho_Ix=y$, $p_rz=y$, and
surjectivity of the actual $\rho_K:K_{r+1}\to K_r$. Then
$\exists z'\in M_{r+1},\ p_{r+1}z'=x\ \wedge\ \rho_Mz'=z$.

Source: derived here. -/
lemma originalSequentialMiddleLift_correct (r : ℕ)
    (x : S.X₃.obj (r + 1 : OrderDual ℕ)) (y : S.X₃.obj (r : OrderDual ℕ))
    (hxy : (ρ S.X₃ r) x = y)
    (z : S.X₂.obj (r : OrderDual ℕ)) (hz : (S.g.app (r : OrderDual ℕ)) z = y)
    (hkernel : Function.Surjective (ρ S.X₁ r)) :
    ∃ z' : S.X₂.obj (r + 1 : OrderDual ℕ),
      (S.g.app (r + 1 : OrderDual ℕ)) z' = x ∧ (ρ S.X₂ r) z' = z := by
  have hs := hS.map (ev (r + 1))
  obtain ⟨m, hm⟩ := hs.moduleCat_surjective_g x
  obtain ⟨k, hk⟩ := originalSequentialBondingError_kernelPrimitive S hS r m z
    (by rw [hm, hxy, hz])
  obtain ⟨k', hk'⟩ := hkernel k
  have hf := congrArg
    (fun f : S.X₁.obj (r + 1 : OrderDual ℕ) ⟶ S.X₂.obj (r : OrderDual ℕ) => f.hom k')
    (S.f.naturality (originalSequentialBondArrow r))
  change (S.f.app (r : OrderDual ℕ)) ((ρ S.X₁ r) k') =
    (ρ S.X₂ r) ((S.f.app (r + 1 : OrderDual ℕ)) k') at hf
  have hg : (S.g.app (r + 1 : OrderDual ℕ)) ((S.f.app (r + 1 : OrderDual ℕ)) k') = 0 := by
    have h := congrArg
      (fun f : S.X₁ ⟶ S.X₃ => (f.app (r + 1 : OrderDual ℕ)).hom k') S.zero
    exact h
  have hf' : (ρ S.X₂ r) ((S.f.app (r + 1 : OrderDual ℕ)) k') = (ρ S.X₂ r) m - z := by
    rw [← hf, hk', hk]
  refine ⟨m - (S.f.app (r + 1 : OrderDual ℕ)) k', ?_, ?_⟩
  · rw [map_sub, hm, hg, sub_zero]
  · rw [map_sub, hf']
    abel

/-- **Compatible targets have compatible actual middle lifts.** Let $R$ be a
ring and $S=(0\to K\xrightarrow{i}M\xrightarrow{p}I\to0)$ an actual short exact
module tower. Assume every original $\rho_K:K_{r+1}\to K_r$ is epic. If
$x_r\in I_r$ satisfy $\rho_Ix_{r+1}=x_r$, then there are $z_r\in M_r$ with
$p_rz_r=x_r$ and $\rho_Mz_{r+1}=z_r$ for every original index $r$.

Source: derived here. -/
lemma originalSequentialShortExact_compatibleLifts
    (x : ∀ r : ℕ, S.X₃.obj (r : OrderDual ℕ))
    (hx : ∀ r, (ρ S.X₃ r) (x (r + 1)) = x r)
    (hkernel : ∀ r, Epi (ρ S.X₁ r)) :
    ∃ z : ∀ r : ℕ, S.X₂.obj (r : OrderDual ℕ),
      (∀ r, (S.g.app (r : OrderDual ℕ)) (z r) = x r) ∧
        ∀ r, (ρ S.X₂ r) (z (r + 1)) = z r := by
  classical
  let P (r : ℕ) := {z : S.X₂.obj (r : OrderDual ℕ) //
    (S.g.app (r : OrderDual ℕ)) z = x r}
  obtain ⟨z0, hz0⟩ := (hS.map (ev 0)).moduleCat_surjective_g (x 0)
  let start : P 0 := ⟨z0, hz0⟩
  have hstep (r : ℕ) (z : P r) :
      ∃ z' : P (r + 1), (ρ S.X₂ r) z'.val = z.val := by
    obtain ⟨z', hclass, hbond⟩ := originalSequentialMiddleLift_correct S hS r
      (x (r + 1)) (x r) (hx r) z.val z.property
      ((ModuleCat.epi_iff_surjective (ρ S.X₁ r)).1 (hkernel r))
    exact ⟨⟨z', hclass⟩, hbond⟩
  let next (r : ℕ) (z : P r) : P (r + 1) := Classical.choose (hstep r z)
  let z : ∀ r, P r := Nat.rec start (fun r zr => next r zr)
  refine ⟨fun r => (z r).val, fun r => (z r).property, ?_⟩
  intro r
  change (ρ S.X₂ r) (next r (z r)).val = (z r).val
  exact Classical.choose_spec (hstep r (z r))

end CategoryTheory.Limits
