/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.Ring.Parity

/-!
# Pseudo-symmetry in multiplicity four

The least semigroup element in each residue class modulo four determines membership.
For three minimal generators, these four thresholds also determine pseudo-symmetry.
-/

namespace MetaMathlibExt

private theorem mem_of_le_of_mod_four {S : AddSubmonoid ℕ} (h4 : 4 ∈ S) {x n : ℕ}
    (hx : x ∈ S) (hle : x ≤ n) (hmod : x % 4 = n % 4) : n ∈ S := by
  have heq : (n / 4 - x / 4) * 4 + x = n := by omega
  rw [← heq, ← smul_eq_mul]
  exact add_mem (nsmul_mem h4 _) hx

-- Membership is equivalent to being at or above a threshold in the same residue class.
private def aboveThreshold (c d e n : ℕ) : Prop :=
  n % 4 = 0 ∨ (c ≤ n ∧ n % 4 = c % 4) ∨ (d ≤ n ∧ n % 4 = d % 4) ∨
    (e ≤ n ∧ n % 4 = e % 4)

private theorem mem_iff_aboveThreshold {a b c d e : ℕ}
    (hc : c ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ))
    (hd : d ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ))
    (he : e ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ))
    (ha : ∀ n, aboveThreshold c d e n → aboveThreshold c d e (a + n))
    (hb : ∀ n, aboveThreshold c d e n → aboveThreshold c d e (b + n)) (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ) ↔ aboveThreshold c d e n := by
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction_left with
    | zero => exact Or.inl rfl
    | add_left x hx y _ hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · unfold aboveThreshold at hy ⊢
        rcases hy with h | ⟨hle, hr⟩ | ⟨hle, hr⟩ | ⟨hle, hr⟩
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact ha y hy
      · exact hb y hy
  · intro hn
    have h4 : 4 ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    rcases hn with h | ⟨hle, hmod⟩ | ⟨hle, hmod⟩ | ⟨hle, hmod⟩
    · exact mem_of_le_of_mod_four h4 (zero_mem _) (Nat.zero_le _) h.symm
    · exact mem_of_le_of_mod_four h4 hc hle hmod.symm
    · exact mem_of_le_of_mod_four h4 hd hle hmod.symm
    · exact mem_of_le_of_mod_four h4 he hle hmod.symm

private theorem frobenius_eq {S : AddSubmonoid ℕ} {F G : ℕ}
    (hF : F ∉ S) (hF_max : ∀ n, F < n → n ∈ S)
    (hG : G ∉ S) (hG_max : ∀ n, G < n → n ∈ S) : F = G :=
  le_antisymm (le_of_not_gt fun h => hF (hG_max F h)) (le_of_not_gt fun h => hG (hF_max G h))

-- One even and one odd generator give thresholds 0, e, o, o + e, in distinct residues.
private theorem frobenius_mixed {o e F : ℕ} (ho : o % 2 = 1) (he : e % 4 = 2)
    (ho_lt : 4 < o) (he_lt : 4 < e) (heo : e < 2 * o)
    (hF : F ∉ AddSubmonoid.closure ({4, o, e} : Set ℕ))
    (hF_max : ∀ n, F < n → n ∈ AddSubmonoid.closure ({4, o, e} : Set ℕ)) :
    F = o + e - 4 := by
  have ho_mem : o ∈ AddSubmonoid.closure ({4, o, e} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have he_mem : e ∈ AddSubmonoid.closure ({4, o, e} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have hm := mem_iff_aboveThreshold he_mem ho_mem (add_mem ho_mem he_mem)
  have hmem : ∀ n, n ∈ AddSubmonoid.closure ({4, o, e} : Set ℕ) ↔
      aboveThreshold e o (o + e) n := by
    apply hm
    · intro n hn
      rcases hn with h | ⟨hle, hmod⟩ | ⟨hle, hmod⟩ | ⟨hle, hmod⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inl (by omega)
    · intro n hn
      rcases hn with h | ⟨hle, hmod⟩ | ⟨hle, hmod⟩ | ⟨hle, hmod⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  refine frobenius_eq hF hF_max ?_ ?_
  · rw [hmem, aboveThreshold]
    omega
  · intro n hn
    rw [hmem, aboveThreshold]
    omega

-- Opposite odd residues give thresholds 0, 2a, a, b; `b < 3a` is precisely the bound
-- needed when adding `a` to the threshold `2a`.
private theorem mem_two_odd {a b : ℕ} (hab : a < b) (hba : b < 3 * a)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hmod : b % 4 ≠ a % 4) (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ) ↔ aboveThreshold (2 * a) a b n := by
  have ha_mem : a ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have hb_mem : b ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h2a_mem : 2 * a ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ) := by
    simpa only [two_mul] using add_mem ha_mem ha_mem
  apply mem_iff_aboveThreshold h2a_mem ha_mem hb_mem
  · intro y hy
    rcases hy with h | ⟨hle, hr⟩ | ⟨hle, hr⟩ | ⟨hle, hr⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inl (by omega)
  · intro y hy
    rcases hy with h | ⟨hle, hr⟩ | ⟨hle, hr⟩ | ⟨hle, hr⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

-- At consecutive odd generators, a reflected pair of gaps can only be the midpoint.
private theorem eq_midpoint_of_two_gaps {a F x : ℕ} (ha : 4 < a) (hao : a % 2 = 1)
    (hF : F = 2 * a - 4) (hx : x ≤ F)
    (hg : ¬ aboveThreshold (2 * a) a (a + 2) x)
    (hg' : ¬ aboveThreshold (2 * a) a (a + 2) (F - x)) : x = F / 2 := by
  have hnot0 : x % 4 ≠ 0 := fun h => hg (Or.inl h)
  have hnot0' : (F - x) % 4 ≠ 0 := fun h => hg' (Or.inl h)
  by_cases hra : x % 4 = a % 4
  · have hra' : (F - x) % 4 = a % 4 := by omega
    have hl : x < a := lt_of_not_ge fun h => hg (Or.inr (Or.inr (Or.inl ⟨h, hra⟩)))
    have hl' : F - x < a :=
      lt_of_not_ge fun h => hg' (Or.inr (Or.inr (Or.inl ⟨h, hra'⟩)))
    omega
  have hrb : x % 4 = (a + 2) % 4 := by omega
  have hrb' : (F - x) % 4 = (a + 2) % 4 := by omega
  have hl : x < a + 2 := lt_of_not_ge fun h => hg (Or.inr (Or.inr (Or.inr ⟨h, hrb⟩)))
  have hl' : F - x < a + 2 :=
    lt_of_not_ge fun h => hg' (Or.inr (Or.inr (Or.inr ⟨h, hrb'⟩)))
  omega

/-- **Pseudo-symmetric semigroups of multiplicity 4 and embedding dimension 3.** Write
$\langle A \rangle$ for the additive submonoid of $\mathbb{N}$ generated by a set $A$. Let $a$, $b$
and $F$ be natural numbers with $4 < a < b$, $a \notin \langle 4 \rangle$ and
$b \notin \langle 4, a \rangle$ (so $\{4, a, b\}$ is the minimal generating set of
$S = \langle 4, a, b \rangle$), and suppose that $F \notin S$ and that every natural number $n > F$
lies in $S$. Then $S$ is pseudo-symmetric, meaning that $F$ is even and $x \in S \iff
F - x \notin S$ for every natural number $x \le F$ with $x \ne F / 2$, if and only if $a$ is odd
and $b = a + 2$.

Source: Morgan Boyers, Natalie Burton, Jeff Rushall, James Warner and Tara Zurick, *On Winning
Strategies in Sylver Coinage When 4 Has Been Chosen*, INTEGERS 24 (2024), Article G2,
Proposition 3, part 2 (`integers-2024-G2-prop-3`). -/
public theorem numericalSemigroup_four_pseudoSymmetric_iff {a b F : ℕ} (ha : 4 < a)
    (hab : a < b) (ha_min : a ∉ AddSubmonoid.closure ({4} : Set ℕ))
    (hb_min : b ∉ AddSubmonoid.closure ({4, a} : Set ℕ))
    (hF : F ∉ AddSubmonoid.closure ({4, a, b} : Set ℕ))
    (hF_max : ∀ n, F < n → n ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ)) :
    (Even F ∧ ∀ x ≤ F, x ≠ F / 2 →
        (x ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ) ↔
          F - x ∉ AddSubmonoid.closure ({4, a, b} : Set ℕ))) ↔
      Odd a ∧ b = a + 2 := by
  have h4_single : 4 ∈ AddSubmonoid.closure ({4} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h4_pair : 4 ∈ AddSubmonoid.closure ({4, a} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have ha_pair : a ∈ AddSubmonoid.closure ({4, a} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have ha0 : a % 4 ≠ 0 := fun h =>
    ha_min (mem_of_le_of_mod_four h4_single (zero_mem _) (Nat.zero_le _) h.symm)
  have hb0 : b % 4 ≠ 0 := fun h =>
    hb_min (mem_of_le_of_mod_four h4_pair (zero_mem _) (Nat.zero_le _) h.symm)
  have hmod : b % 4 ≠ a % 4 := fun h =>
    hb_min (mem_of_le_of_mod_four h4_pair ha_pair hab.le h.symm)
  have ha_odd : Odd a ↔ a % 2 = 1 := by
    constructor
    · rintro ⟨k, hk⟩
      omega
    · intro h
      exact ⟨a / 2, by omega⟩
  by_cases hao : a % 2 = 1
  · by_cases hbo : b % 2 = 1
    · have hba : b < 3 * a := by
        by_contra! h
        have h3 : 3 * a ∈ AddSubmonoid.closure ({4, a} : Set ℕ) := by
          simpa only [smul_eq_mul] using nsmul_mem ha_pair 3
        exact hb_min (mem_of_le_of_mod_four h4_pair h3 h (by omega))
      have hmem := mem_two_odd hab hba hao hbo hmod
      have hF_lt (hlt : b < 2 * a) : F = 2 * a - 4 := by
        refine frobenius_eq hF hF_max ?_ ?_
        · rw [hmem, aboveThreshold]
          omega
        · intro n hn
          rw [hmem, aboveThreshold]
          omega
      have hF_ge (hge : 2 * a ≤ b) : F = b - 4 := by
        refine frobenius_eq hF hF_max ?_ ?_
        · rw [hmem, aboveThreshold]
          omega
        · intro n hn
          rw [hmem, aboveThreshold]
          omega
      constructor
      · rintro ⟨hEven, hreflect⟩
        have hlt : b < 2 * a := by
          by_contra! h
          have heq := hF_ge h
          obtain ⟨k, hk⟩ := hEven
          omega
        have heq := hF_lt hlt
        refine ⟨ha_odd.mpr hao, ?_⟩
        have hx : b - 4 ∉ AddSubmonoid.closure ({4, a, b} : Set ℕ) := by
          rw [hmem, aboveThreshold]
          omega
        have hy : F - (b - 4) ∉ AddSubmonoid.closure ({4, a, b} : Set ℕ) := by
          rw [hmem, aboveThreshold]
          omega
        by_contra hne
        exact hx ((hreflect (b - 4) (by omega) (by omega)).mpr hy)
      · rintro ⟨_, rfl⟩
        have heq := hF_lt (by omega)
        refine ⟨⟨a - 2, by omega⟩, fun x hx hmid => ⟨?_, ?_⟩⟩
        · intro hxmem hymem
          exact hF (Nat.add_sub_of_le hx ▸ add_mem hxmem hymem)
        · intro hy
          by_contra hxgap
          exact hmid (eq_midpoint_of_two_gaps ha hao heq hx
            (fun h => hxgap (hmem x |>.mpr h)) (fun h => hy (hmem (F - x) |>.mpr h)))
    · have h2a : 2 * a ∈ AddSubmonoid.closure ({4, a} : Set ℕ) := by
        simpa only [two_mul] using add_mem ha_pair ha_pair
      have hlt : b < 2 * a := by
        by_contra! h
        exact hb_min (mem_of_le_of_mod_four h4_pair h2a h (by omega))
      have heq := frobenius_mixed hao (show b % 4 = 2 by omega) ha (by omega) hlt hF hF_max
      refine iff_of_false ?_ (fun h => hbo (by rw [h.2]; omega))
      rintro ⟨⟨k, hk⟩, _⟩
      omega
  · by_cases hbo : b % 2 = 1
    · have heq := frobenius_mixed hbo (show a % 4 = 2 by omega) (by omega) ha
          (show a < 2 * b by omega) (by simpa only [Set.pair_comm a b] using hF)
          (by simpa only [Set.pair_comm a b] using hF_max)
      refine iff_of_false ?_ (fun h => hao (ha_odd.mp h.1))
      rintro ⟨⟨k, hk⟩, _⟩
      omega
    · have even_mem {n : ℕ} (hn : n ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ)) :
          n % 2 = 0 := by
        induction hn using AddSubmonoid.closure_induction with
        | zero => rfl
        | mem x hx =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> omega
        | add x y _ _ hx hy => omega
      have h1 := even_mem (hF_max (F + 1) (by omega))
      have h2 := even_mem (hF_max (F + 2) (by omega))
      omega

end MetaMathlibExt
