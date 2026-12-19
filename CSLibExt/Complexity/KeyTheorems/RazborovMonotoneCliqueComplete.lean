/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Razborov: monotone circuits for clique need superpolynomial size

Source:
A. A. Razborov, "Lower bounds on the monotone complexity of some Boolean functions", Soviet
Mathematics Doklady 31 (1985), 354-357.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.RazborovMonotoneClique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CSLibExt.Computability.Complexity.ACGateBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Density
import Mathlib.Data.Fintype.BigOperators

namespace MetaMathlibExt.Complexity.KeyTheorems.RazborovMonotoneClique

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

@[expose] public section

/-!
# Razborov: monotone circuits for clique need superpolynomial size

Monotone circuits (AND/OR only, no NOT, no MOD) computing the `n / 3`-clique function on `n`
vertices need superpolynomial size: for every polynomial `p` there is a vertex count `n` such
that every well-formed monotone circuit computing clique on `n^2` adjacency-matrix bits has
more than `p (n^2)` gates. Adjacency is read row-major from the input bitstring via `getD`.

Razborov's theorem itself concerns `CLIQUE(m, s)`, cliques of size `s` in graphs on `m`
vertices: monotone circuits (fan-in two) need size `m ^ Ω(log m)` for `s` about `(log m) / 4`,
and size `Ω(m ^ s / (log m) ^ (2 s))` for fixed `s`; Alon and Boppana sharpened the method to
`exp (Ω ((m / log m) ^ (1/3)))` for `s` about `(m / (8 log m)) ^ (2/3)` (as summarised in
N. Alon and R. B. Boppana, *The monotone circuit complexity of Boolean functions*,
Combinatorica 7 (1987), 1-22, Section 1). The statement here, for cliques of size `⌊n/3⌋`,
follows by padding: setting to `1` every input bit that involves `⌊n/3⌋ - s` chosen vertices
turns a monotone circuit for the `⌊n/3⌋`-clique function on `n` vertices into one, no larger
after constant propagation, for `s`-cliques on the remaining `m ≥ 2n/3` vertices. Gates here
have unbounded fan-in. Inputs are themselves `var` gates of the list, so a gate can reference
only earlier gates, at most `g` distinct ones; a circuit with `g` gates therefore has a
fan-in-two equivalent with at most `g ^ 2` gates, and superpolynomial bounds transfer.
-/

/-- **The clique function `CLIQUE(n, s)` on adjacency-matrix bits.** For a bitstring `x` read
as an `n × n` adjacency matrix in row-major order (positions beyond the end read as false),
the graph has a clique of size `s`: a set of `s` vertices among `0, …, n - 1` whose entries
`(a, b)` are true for all distinct `a, b` in it. `cliqueHolds n` is `cliqueOfSize n (n / 3)`. -/
def cliqueOfSize (n s : ℕ) (x : List Bool) : Prop :=
  ∃ S : Finset ℕ, S.card = s ∧ (∀ v ∈ S, v < n) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → x.getD (a * n + b) false = true

end

open Finset

attribute [local instance] Classical.propDecidable

/-! ### Alon–Boppana hitting-set compression and error estimates -/

section AlonBoppana

variable {V : Type*} [DecidableEq V]

private abbrev Family (V : Type*) := Finset (Finset V)

private def accepts (F : Family V) (a : Finset V → Prop) : Prop :=
  ∃ A ∈ F, a A

private def colourful {q : ℕ} (c : V → Fin q) (S : Finset V) : Prop :=
  Set.InjOn c S

private lemma dens_forced [Fintype V] {q : ℕ} (hq : 0 < q) (S : Finset V)
    (E : Finset (V → Fin q))
    (h : ∀ f ∈ E, ∀ g ∈ E, (∀ x ∉ S, f x = g x) → f = g) :
    E.dens * (q : ℚ≥0) ^ S.card ≤ 1 := by
  have hinj : Function.Injective (fun f : E ↦ fun x : ↥(univ \ S) ↦ f.val x) := by
    intro f g he
    apply Subtype.ext
    apply h _ f.property _ g.property
    intro x hx
    exact congrFun he ⟨x, by simpa using hx⟩
  have hc := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hc
  have hcount : E.card * q ^ S.card ≤ q ^ Fintype.card V := calc
    _ ≤ q ^ (univ \ S).card * q ^ S.card := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [← pow_add, card_sdiff_add_card_eq_card (subset_univ S), card_univ]
  rw [dens, div_mul_eq_mul_div, div_le_one]
  · simpa [Fintype.card_fun] using (show (E.card : ℚ≥0) * (q : ℚ≥0) ^ S.card ≤
      q ^ Fintype.card V by exact_mod_cast hcount)
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    positivity

private lemma dens_union_bound {T I : Type*} [Fintype T] [DecidableEq T]
    (s : Finset I) (e : I → Finset T) (b : ℚ≥0) (h : ∀ i ∈ s, (e i).dens ≤ b) :
    (s.biUnion e).dens ≤ s.card * b := by
  rw [dens]
  have hc := @Finset.card_biUnion_le I T _ s e
  calc
    _ ≤ (∑ i ∈ s, ((e i).card : ℚ≥0)) / Fintype.card T := by
      gcongr
      exact_mod_cast hc
    _ = ∑ i ∈ s, (e i).dens := by simp [dens, Finset.sum_div]
    _ ≤ _ := by simpa using (sum_le_sum (s := s) h)

private lemma dens_prod {P N : Type*} [Fintype P] [Fintype N] (a : Finset P) (b : Finset N) :
    (a ×ˢ b).dens = a.dens * b.dens := by
  simp [dens, div_mul_div_comm]

/-- A family of sets of size at most `w` is an antichain. -/
private def IsAnti (F : Family V) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B

/-- Keep only inclusion-minimal members of `F`. -/
private noncomputable def minTerms (F : Family V) : Family V :=
  F.filter (fun A ↦ ∀ B ∈ F, B ⊆ A → B = A)

private lemma minTerms_subset (F : Family V) : minTerms F ⊆ F :=
  filter_subset _ _

private lemma minTerms_isAnti (F : Family V) : IsAnti (minTerms F) := by
  intro A hA B hB hAB
  exact (mem_filter.mp hB).2 A (mem_filter.mp hA).1 hAB

private lemma exists_mem_minTerms_subset (F : Family V) {A : Finset V} (hA : A ∈ F) :
    ∃ B ∈ minTerms F, B ⊆ A := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hmin : ∀ B ∈ F, B ⊆ A → B = A
    · exact ⟨A, mem_filter.mpr ⟨hA, hmin⟩, Subset.rfl⟩
    · push Not at hmin
      obtain ⟨B, hBF, hBA, hne⟩ := hmin
      have hlt : B.card < n := by
        rw [← hn]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hne⟩)
      obtain ⟨C, hCm, hCB⟩ := ih B.card hlt hBF rfl
      exact ⟨C, hCm, hCB.trans hBA⟩

/-- Key Alon–Boppana hitting-set lemma (without any `w!` factor): any antichain `F` of sets of
size `≤ w` with `|F| > (p - 1)^w` (for `p ≥ 2`) contains a proper kernel `K ∉ F` whose link
`{A \ K : A ∈ F, K ⊆ A}` has hitting-set number at least `p`. -/
private lemma exists_large_tau (w p : ℕ) (hp : 2 ≤ p) :
    ∀ F : Family V, IsAnti F → (∀ A ∈ F, A.card ≤ w) → (p - 1) ^ w < F.card →
      ∃ K : Finset V, K ∉ F ∧
        ∀ H : Finset V, H.card < p → ∃ A ∈ F, K ⊆ A ∧ Disjoint (A \ K) H := by
  induction w with
  | zero =>
    intro F _ hw hc
    have hsub : F ⊆ {∅} := by
      intro A hA
      rw [mem_singleton, ← card_eq_zero]
      exact Nat.eq_zero_of_le_zero (hw A hA)
    have h1 := card_le_card hsub
    simp at h1 hc
    omega
  | succ w ih =>
    intro F hAnti hw hc
    have hF2 : 2 ≤ F.card := by
      have : 1 ≤ (p - 1) ^ (w + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hempty : ∅ ∉ F := by
      intro h0
      obtain ⟨A, hA, hne⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) ∅
      exact hne (hAnti ∅ h0 A hA (empty_subset A)).symm
    by_cases htau : ∀ H : Finset V, H.card < p → ∃ A ∈ F, Disjoint A H
    · refine ⟨∅, hempty, fun H hH ↦ ?_⟩
      obtain ⟨A, hA, hdisj⟩ := htau H hH
      exact ⟨A, hA, empty_subset A, by simpa using hdisj⟩
    · push Not at htau
      obtain ⟨H, hHp, hHit⟩ := htau
      have hcover : F ⊆ H.biUnion (fun x ↦ F.filter (x ∈ ·)) := by
        intro A hA
        have hnd := hHit A hA
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hxA, hxH⟩ := hnd
        exact mem_biUnion.mpr ⟨x, hxH, mem_filter.mpr ⟨hA, hxA⟩⟩
      have hex : ∃ x ∈ H, (p - 1) ^ w < (F.filter (x ∈ ·)).card := by
        by_contra h
        push Not at h
        have hle : F.card ≤ H.card * (p - 1) ^ w := calc
          F.card ≤ (H.biUnion (fun x ↦ F.filter (x ∈ ·))).card := card_le_card hcover
          _ ≤ ∑ x ∈ H, (F.filter (x ∈ ·)).card := card_biUnion_le
          _ ≤ ∑ _x ∈ H, (p - 1) ^ w := sum_le_sum h
          _ = H.card * (p - 1) ^ w := by simp
        have hHle : H.card ≤ p - 1 := by omega
        have hmul : H.card * (p - 1) ^ w ≤ (p - 1) ^ (w + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hHle
        omega
      obtain ⟨x, _, hxcard⟩ := hex
      let Fx := F.filter (x ∈ ·)
      let F₁ : Family V := Fx.image (fun A ↦ A.erase x)
      have hinj : Set.InjOn (fun A : Finset V ↦ A.erase x) (Fx : Set (Finset V)) := by
        intro A hA B hB hEq
        dsimp only at hEq
        have hxA : x ∈ A := (mem_filter.mp hA).2
        have hxB : x ∈ B := (mem_filter.mp hB).2
        rw [← insert_erase hxA, ← insert_erase hxB, hEq]
      have hF₁card : (p - 1) ^ w < F₁.card := by
        rwa [card_image_of_injOn hinj]
      have hF₁anti : IsAnti F₁ := by
        intro B₁ hB₁ B₂ hB₂ hsub
        obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hB₁
        obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hB₂
        have hx₁ : x ∈ A₁ := (mem_filter.mp hA₁).2
        have hx₂ : x ∈ A₂ := (mem_filter.mp hA₂).2
        have hAsub : A₁ ⊆ A₂ := by
          rw [← insert_erase hx₁, ← insert_erase hx₂]
          exact insert_subset_insert x hsub
        rw [hAnti A₁ (mem_filter.mp hA₁).1 A₂ (mem_filter.mp hA₂).1 hAsub]
      have hF₁w : ∀ B ∈ F₁, B.card ≤ w := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        have hxA : x ∈ A := (mem_filter.mp hA).2
        have hAw := hw A (mem_filter.mp hA).1
        rw [card_erase_of_mem hxA]
        omega
      obtain ⟨K₁, hK₁not, hK₁tau⟩ := ih F₁ hF₁anti hF₁w hF₁card
      have hxK₁ : x ∉ K₁ := by
        obtain ⟨B, hB, hK₁B, _⟩ := hK₁tau ∅ (by simp; omega)
        obtain ⟨A, _, rfl⟩ := mem_image.mp hB
        exact fun hx ↦ (notMem_erase x A) (hK₁B hx)
      refine ⟨insert x K₁, ?_, ?_⟩
      · intro hmem
        apply hK₁not
        have hxmem : insert x K₁ ∈ Fx := mem_filter.mpr ⟨hmem, mem_insert_self x K₁⟩
        exact mem_image.mpr ⟨insert x K₁, hxmem, erase_insert hxK₁⟩
      · intro H' hH'
        obtain ⟨B, hB, hK₁B, hdisj⟩ := hK₁tau H' hH'
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        have hAF : A ∈ F := (mem_filter.mp hA).1
        have hxA : x ∈ A := (mem_filter.mp hA).2
        refine ⟨A, hAF, insert_subset_iff.mpr ⟨hxA, hK₁B.trans (erase_subset x A)⟩, ?_⟩
        have hsdiff : A \ insert x K₁ = A.erase x \ K₁ := by
          ext y
          simp only [mem_sdiff, mem_insert, mem_erase, not_or]
          tauto
        rwa [hsdiff]

/-- Alon–Boppana negative error bound for plucking a link of hitting-set number `≥ p`:
a random `q`-colouring is colourful on `K` while failing on every `A ∈ F_K` with density at
most `(w^2 / q)^p`. -/
private lemma tau_error [Fintype V] [Nonempty V] {q w p : ℕ} (hq : 0 < q) (hw0 : 0 < w)
    (F : Family V) (K : Finset V)
    (hK_sub : ∀ A ∈ F, K ⊆ A) (hw : ∀ A ∈ F, A.card ≤ w)
    (htau : ∀ H : Finset V, H.card < p → ∃ A ∈ F, Disjoint (A \ K) H) :
    (univ.filter (fun c : V → Fin q ↦ colourful c K ∧ ∀ A ∈ F, ¬ colourful c A)).dens ≤
      ((w * w : ℕ) : ℚ≥0) ^ p / (q : ℚ≥0) ^ p := by
  -- For each small H, deterministically pick a set A ∈ F with Disjoint (A \ K) H
  let pickSet (H : Finset V) : Finset V :=
    if h : H.card < p then Classical.choose (htau H h) else ∅
  have hpick_mem {H : Finset V} (h : H.card < p) : pickSet H ∈ F := by
    simp only [pickSet, dite_eq_left, h]
    exact (Classical.choose_spec (htau H h)).1
  have hpick_disj {H : Finset V} (h : H.card < p) : Disjoint (pickSet H \ K) H := by
    simp only [pickSet, dite_eq_left, h]
    exact (Classical.choose_spec (htau H h)).2
  -- For any nonempty set A with A.card ≤ w, fix a surjection Fin w → A
  let enum (A : Finset V) (i : Fin w) : V :=
    if h : i.val < A.toList.length then A.toList[i.val]
    else if h0 : A.Nonempty then h0.choose else Classical.arbitrary V
  have henum_surj {A : Finset V} (hAw : A.card ≤ w) {v : V} (hv : v ∈ A) :
      ∃ i : Fin w, enum A i = v := by
    have hvL : v ∈ A.toList := mem_toList.mpr hv
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hvL
    have hlt : idx < w := lt_of_lt_of_le hidx (by simpa [length_toList] using hAw)
    refine ⟨⟨idx, hlt⟩, ?_⟩
    dsimp only [enum]
    split_ifs
    exact hget
  -- Given z : Fin p → Fin w × Fin w, recursively build the sequence of pairs (u_i, v_i)
  let seq (z : Fin p → Fin w × Fin w) : ∀ k : ℕ, k ≤ p → Finset V × List (V × V) :=
    Nat.rec (fun _ ↦ (∅, [])) (fun k ih hkp ↦
      let prev := ih (Nat.le_of_succ_le hkp)
      let A := pickSet prev.1
      let u := enum A (z ⟨k, hkp⟩).1
      let v := enum A (z ⟨k, hkp⟩).2
      (insert u prev.1, prev.2 ++ [(u, v)]))
  let pairs (z : Fin p → Fin w × Fin w) : List (V × V) := (seq z p le_rfl).2
  have hseq_len (z : Fin p → Fin w × Fin w) (k : ℕ) (hk : k ≤ p) :
      (seq z k hk).2.length = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [seq, List.length_append, List.length_singleton]
      rw [ih (Nat.le_of_succ_le hk)]
  have hseq_card (z : Fin p → Fin w × Fin w) (k : ℕ) (hk : k ≤ p) :
      (seq z k hk).1.card ≤ k := by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih (Nat.le_of_succ_le hk)))
  have hseq_fst_eq (z : Fin p → Fin w × Fin w) (k : ℕ) (hk : k ≤ p) :
      (seq z k hk).1 = ((seq z k hk).2.map Prod.fst).toFinset := by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      simp only [seq, List.map_append, List.map_singleton, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, union_singleton]
      rw [ih (Nat.le_of_succ_le hk)]
  let uVal (z : Fin p → Fin w × Fin w) (i : Fin p) : V :=
    ((pairs z)[i.val]'(by rw [hseq_len z p le_rfl]; exact i.isLt)).1
  let vVal (z : Fin p → Fin w × Fin w) (i : Fin p) : V :=
    ((pairs z)[i.val]'(by rw [hseq_len z p le_rfl]; exact i.isLt)).2
  let valid (z : Fin p → Fin w × Fin w) : Prop :=
    ∀ i : Fin p, uVal z i ≠ vVal z i ∧
      (∀ j : Fin p, j < i → uVal z i ≠ uVal z j ∧ vVal z i ≠ uVal z j)
  let E (z : Fin p → Fin w × Fin w) : Finset (V → Fin q) :=
    univ.filter (fun c ↦ valid z ∧ ∀ i : Fin p, c (uVal z i) = c (vVal z i))
  -- Show E z has density ≤ 1 / q^p
  have hbound (z : Fin p → Fin w × Fin w) : (E z).dens ≤ 1 / (q : ℚ≥0) ^ p := by
    by_cases hz : valid z
    · have hu_inj : Function.Injective (uVal z) := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hz j).2 i hlt |>.1 hij.symm
        · exact (hz i).2 j hgt |>.1 hij
      let D : Finset V := univ.image (uVal z)
      have hDcard : D.card = p := by
        simp [D, card_image_of_injective _ hu_inj]
      have hforced := dens_forced hq D (E z) (by
        intro f hf g hg he
        have hfgD :
            ∀ d : ℕ, ∀ i : Fin p, p - 1 - i.val = d → f (uVal z i) = g (uVal z i) := by
          intro d
          induction d using Nat.strong_induction_on with
          | _ d ih =>
            intro i hi
            have hf_eq := (mem_filter.mp hf).2.2 i
            have hg_eq := (mem_filter.mp hg).2.2 i
            rw [hf_eq, hg_eq]
            by_cases hvD : vVal z i ∈ D
            · obtain ⟨j, -, hj⟩ := mem_image.mp hvD
              rw [← hj]
              have hij : i < j := by
                by_contra hle
                push Not at hle
                rcases eq_or_lt_of_le hle with hjeq | hlt
                · exact (hz i).1 (hjeq ▸ hj)
                · exact (hz i).2 j hlt |>.2 hj.symm
              exact ih (p - 1 - j.val) (by omega) j rfl
            · exact he (vVal z i) hvD
        funext x
        by_cases hx : x ∈ D
        · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
          exact hfgD (p - 1 - i.val) i rfl
        · exact he x hx)
      apply (le_div_iff₀ (by positivity)).2
      rwa [hDcard] at hforced
    · have hem : E z = ∅ := by simp [E, hz]
      simp [hem]
  -- Show every bad colouring c lies in E z for some z
  have hcover :
      univ.filter (fun c : V → Fin q ↦ colourful c K ∧ ∀ A ∈ F, ¬ colourful c A) ⊆
      (univ : Finset (Fin p → Fin w × Fin w)).biUnion E := by
    intro c hc
    obtain ⟨hcK, hcF⟩ := (mem_filter.mp hc).2
    -- Build z step by step for k = 0..p
    have hbuild : ∀ k : ℕ, (hk : k ≤ p) →
        ∃ z : Fin p → Fin w × Fin w,
          (∀ x ∈ (seq z k hk).1, x ∉ K) ∧
          (∀ i : ℕ, (hi : i < k) →
            let pr := (seq z k hk).2[i]'(by rw [hseq_len]; exact hi)
            pr.1 ≠ pr.2 ∧ c pr.1 = c pr.2 ∧
            ∀ j : ℕ, (hj : j < i) →
              let pr' := (seq z k hk).2[j]'(by rw [hseq_len]; exact hj.trans hi)
              pr.1 ≠ pr'.1 ∧ pr.2 ≠ pr'.1) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ ↦ (⟨0, hw0⟩, ⟨0, hw0⟩), by simp [seq], fun _ hi ↦ by omega⟩
      | succ k ih =>
        intro hkp
        obtain ⟨z₀, hzK, hzProp⟩ := ih (Nat.le_of_succ_le hkp)
        let H := (seq z₀ k (Nat.le_of_succ_le hkp)).1
        have hHcard : H.card < p := lt_of_le_of_lt (hseq_card z₀ k _) hkp
        let A := pickSet H
        have hAF : A ∈ F := hpick_mem hHcard
        have hKA : K ⊆ A := hK_sub A hAF
        have hAw : A.card ≤ w := hw A hAF
        have hdisj : Disjoint (A \ K) H := hpick_disj hHcard
        have hnc : ¬ colourful c A := hcF A hAF
        simp only [colourful, Set.InjOn, not_forall] at hnc
        obtain ⟨a, haA, b, hbA, hcab, hab⟩ := hnc
        have hpair : ∃ u v, u ∈ A \ K ∧ v ∈ A ∧ u ≠ v ∧ c u = c v := by
          by_cases haK : a ∈ K
          · exact ⟨b, a, mem_sdiff.mpr ⟨hbA, fun hbK ↦ hab (hcK haK hbK hcab)⟩,
              haA, Ne.symm hab, hcab.symm⟩
          · exact ⟨a, b, mem_sdiff.mpr ⟨haA, haK⟩, hbA, hab, hcab⟩
        obtain ⟨u, v, huAK, hvA, huv, hcuv⟩ := hpair
        have huA : u ∈ A := (mem_sdiff.mp huAK).1
        have huK : u ∉ K := (mem_sdiff.mp huAK).2
        obtain ⟨iu, hiu⟩ := henum_surj hAw huA
        obtain ⟨iv, hiv⟩ := henum_surj hAw hvA
        let z : Fin p → Fin w × Fin w := fun idx ↦
          if idx.val = k then (iu, iv) else z₀ idx
        have hseq_eq : ∀ j : ℕ, (hj : j ≤ k) →
            seq z j (hj.trans (Nat.le_of_succ_le hkp)) =
            seq z₀ j (hj.trans (Nat.le_of_succ_le hkp)) := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj =>
            intro hjk
            simp only [seq]
            have hprev := ihj (Nat.le_of_succ_le hjk)
            have hne : j ≠ k := by omega
            have hzj : z ⟨j, hjk.trans (Nat.le_of_succ_le hkp)⟩ =
                z₀ ⟨j, hjk.trans (Nat.le_of_succ_le hkp)⟩ := by simp [z, hne]
            change (insert (enum (pickSet (seq z j _).1) (z ⟨j, _⟩).1) (seq z j _).1,
              (seq z j _).2 ++ [(enum (pickSet (seq z j _).1) (z ⟨j, _⟩).1,
                enum (pickSet (seq z j _).1) (z ⟨j, _⟩).2)]) =
              (insert (enum (pickSet (seq z₀ j _).1) (z₀ ⟨j, _⟩).1) (seq z₀ j _).1,
              (seq z₀ j _).2 ++ [(enum (pickSet (seq z₀ j _).1) (z₀ ⟨j, _⟩).1,
                enum (pickSet (seq z₀ j _).1) (z₀ ⟨j, _⟩).2)])
            rw [hprev, hzj]
        have hprev_eq := hseq_eq k le_rfl
        have hzk : z ⟨k, hkp⟩ = (iu, iv) := by simp [z]
        have hstep_seq : seq z (k + 1) hkp =
            (insert u H, (seq z₀ k (Nat.le_of_succ_le hkp)).2 ++ [(u, v)]) := by
          change (insert (enum (pickSet (seq z k _).1) (z ⟨k, hkp⟩).1) (seq z k _).1,
            (seq z k _).2 ++ [(enum (pickSet (seq z k _).1) (z ⟨k, hkp⟩).1,
              enum (pickSet (seq z k _).1) (z ⟨k, hkp⟩).2)]) = _
          rw [hprev_eq, hzk]
          exact Prod.ext (by rw [hiu]) (by rw [hiu, hiv])
        refine ⟨z, ?_, ?_⟩
        · rw [hstep_seq]
          intro x hx
          rcases mem_insert.mp hx with rfl | hxH
          · exact huK
          · exact hzK x hxH
        · intro i hi
          simp only [hstep_seq]
          have hlen0 : (seq z₀ k (Nat.le_of_succ_le hkp)).2.length = k := hseq_len z₀ k _
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
          · have hget_i : ((seq z₀ k (Nat.le_of_succ_le hkp)).2 ++ [(u, v)])[i]'(by
                simp [hlen0]; omega) =
                (seq z₀ k (Nat.le_of_succ_le hkp)).2[i]'(by omega) :=
              List.getElem_append_left (by omega)
            simp only [hget_i]
            obtain ⟨h1, h2, h3⟩ := hzProp i hik
            refine ⟨h1, h2, fun j hj ↦ ?_⟩
            have hget_j : ((seq z₀ k (Nat.le_of_succ_le hkp)).2 ++ [(u, v)])[j]'(by
                simp [hlen0]; omega) =
                (seq z₀ k (Nat.le_of_succ_le hkp)).2[j]'(by omega) :=
              List.getElem_append_left (by omega)
            simp only [hget_j]
            exact h3 j hj
          · have hget_k : ((seq z₀ i (Nat.le_of_succ_le hkp)).2 ++ [(u, v)])[i]'(by
                simp [hlen0]) = (u, v) := by
              rw [List.getElem_append_right (by omega)]
              simp [hlen0]
            simp only [hget_k]
            refine ⟨huv, hcuv, fun j hj ↦ ?_⟩
            have hget_j : ((seq z₀ i (Nat.le_of_succ_le hkp)).2 ++ [(u, v)])[j]'(by
                simp [hlen0]; omega) =
                (seq z₀ i (Nat.le_of_succ_le hkp)).2[j]'(by omega) :=
              List.getElem_append_left (by omega)
            simp only [hget_j]
            have hjH : ((seq z₀ i (Nat.le_of_succ_le hkp)).2[j]'(by omega)).1 ∈ H := by
              dsimp [H]
              rw [hseq_fst_eq z₀ i (Nat.le_of_succ_le hkp)]
              exact List.mem_toFinset.mpr (List.mem_map.mpr
                ⟨(seq z₀ i (Nat.le_of_succ_le hkp)).2[j]'(by omega), List.getElem_mem _, rfl⟩)
            have hu_not_H : u ∉ H := Finset.disjoint_left.mp hdisj huAK
            have hv_not_H : v ∉ H := by
              by_cases hvK : v ∈ K
              · exact fun hvH ↦ hzK v hvH hvK
              · exact Finset.disjoint_left.mp hdisj (mem_sdiff.mpr ⟨hvA, hvK⟩)
            exact ⟨fun heq ↦ hu_not_H (heq ▸ hjH), fun heq ↦ hv_not_H (heq ▸ hjH)⟩
    obtain ⟨z, _, hzProp⟩ := hbuild p le_rfl
    refine mem_biUnion.mpr ⟨z, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · intro i
      obtain ⟨h1, _, h3⟩ := hzProp i.val i.isLt
      exact ⟨h1, fun j hji ↦ h3 j.val hji⟩
    · intro i
      exact (hzProp i.val i.isLt).2.1
  calc
    _ ≤ ((univ : Finset (Fin p → Fin w × Fin w)).biUnion E).dens := dens_le_dens hcover
    _ ≤ _ := dens_union_bound univ E _ (fun z _ ↦ hbound z)
    _ = ((w * w : ℕ) : ℚ≥0) ^ p / (q : ℚ≥0) ^ p := by
      rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        mul_one_div]
      push_cast
      rfl

/-- A family `F` is `p`-compressed if it is an antichain and no `K ∉ F` has link hitting-set
number `≥ p`. -/
private def IsCompressed (p : ℕ) (F : Family V) : Prop :=
  IsAnti F ∧ ∀ K : Finset V, K ∉ F →
    ∃ H : Finset V, H.card < p ∧ ∀ A ∈ F, K ⊆ A → ¬ Disjoint (A \ K) H

private lemma isCompressed_card_le {p w : ℕ} (hp : 2 ≤ p) {F : Family V}
    (hc : IsCompressed p F) (hw : ∀ A ∈ F, A.card ≤ w) : F.card ≤ (p - 1) ^ w := by
  by_contra hgt
  push Not at hgt
  obtain ⟨K, hKnot, hKtau⟩ := exists_large_tau w p hp F hc.1 hw hgt
  obtain ⟨H, hHp, hHit⟩ := hc.2 K hKnot
  obtain ⟨A, hAF, hKA, hdisj⟩ := hKtau H hHp
  exact hHit A hAF hKA hdisj

private def negCost (w p q : ℕ) : ℚ≥0 :=
  ((w * w : ℕ) : ℚ≥0) ^ p / (q : ℚ≥0) ^ p

private noncomputable def gain [Fintype V] (F G : Family V) (q : ℕ) : Finset (V → Fin q) :=
  univ.filter (fun c ↦ accepts G (colourful c) ∧ ¬ accepts F (colourful c))

/-- Repeatedly pluck links of hitting-set number `≥ p` until the family is `p`-compressed. -/
private lemma compress [Fintype V] [Nonempty V] (w p q : ℕ) (hq : 0 < q) (hw : 1 ≤ w)
    (hp : 2 ≤ p)
    (F : Family V) (hF : ∀ A ∈ F, A.card ≤ w) :
    ∃ G : Family V, IsCompressed p G ∧ (∀ A ∈ G, A.card ≤ w) ∧
      (∀ A ∈ F, ∃ B ∈ G, B ⊆ A) ∧ (gain F G q).dens ≤ F.card * negCost w p q := by
  let M := minTerms F
  have hMsub : M ⊆ F := minTerms_subset F
  have hManti : IsAnti M := minTerms_isAnti F
  have hMw : ∀ A ∈ M, A.card ≤ w := fun A hA ↦ hF A (hMsub hA)
  by_cases hcomp : IsCompressed p M
  · refine ⟨M, hcomp, hMw, fun A hA ↦ exists_mem_minTerms_subset F hA, ?_⟩
    have hgain : gain F M q = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro c hc
      obtain ⟨⟨A, hAM, hcol⟩, hnotF⟩ := (mem_filter.mp hc).2
      exact hnotF ⟨A, hMsub hAM, hcol⟩
    simp [hgain]
  · have hex : ∃ K : Finset V, K ∉ M ∧
        ∀ H : Finset V, H.card < p → ∃ A ∈ M, K ⊆ A ∧ Disjoint (A \ K) H := by
      simp only [IsCompressed, hManti, true_and, not_forall] at hcomp
      obtain ⟨K, hK⟩ := hcomp
      push Not at hK
      exact ⟨K, hK.1, hK.2⟩
    obtain ⟨K, hKnot, hKtau⟩ := hex
    let FK := M.filter (fun A ↦ K ⊆ A)
    have hFK2 : 2 ≤ FK.card := by
      obtain ⟨A₁, hA₁M, hKA₁, _⟩ := hKtau ∅ (by simp; omega)
      have hne1 : (A₁ \ K).Nonempty := by
        rw [sdiff_nonempty]
        intro hsub
        exact hKnot (Subset.antisymm hKA₁ hsub ▸ hA₁M)
      obtain ⟨x, hx⟩ := hne1
      obtain ⟨A₂, hA₂M, hKA₂, hdisj⟩ := hKtau {x} (by simpa using (show 1 < p by omega))
      have hne12 : A₁ ≠ A₂ := by
        intro heq
        subst heq
        exact (Finset.disjoint_left.mp hdisj hx) (mem_singleton_self x)
      have hsub12 : {A₁, A₂} ⊆ FK := by
        intro A hA
        rcases mem_insert.mp hA with rfl | hA2
        · exact mem_filter.mpr ⟨hA₁M, hKA₁⟩
        · rw [mem_singleton.mp hA2]
          exact mem_filter.mpr ⟨hA₂M, hKA₂⟩
      calc 2 = ({A₁, A₂} : Finset (Finset V)).card := (card_pair hne12).symm
        _ ≤ FK.card := card_le_card hsub12
    let F' := insert K (M \ FK)
    have hsmall : F'.card + 1 ≤ F.card := by
      have h1 := card_insert_le K (M \ FK)
      have h2 := card_sdiff_add_card_eq_card (filter_subset (fun A ↦ K ⊆ A) M)
      have h3 := card_le_card hMsub
      dsimp only [F', FK] at h1 h2 hFK2 ⊢
      omega
    have hKw : K.card ≤ w := by
      obtain ⟨A₁, hA₁M, hKA₁, _⟩ := hKtau ∅ (by simp; omega)
      exact (card_le_card hKA₁).trans (hMw A₁ hA₁M)
    have hF'w : ∀ A ∈ F', A.card ≤ w := by
      intro A hA
      rcases mem_insert.mp hA with rfl | hA'
      · exact hKw
      · exact hMw A (mem_sdiff.mp hA').1
    obtain ⟨G, hGcomp, hGw, hGsub, hGe⟩ := compress w p q hq hw hp F' hF'w
    refine ⟨G, hGcomp, hGw, ?_, ?_⟩
    · intro A hA
      obtain ⟨A', hA'M, hA'A⟩ := exists_mem_minTerms_subset F hA
      by_cases hKA' : K ⊆ A'
      · obtain ⟨B, hBG, hBK⟩ := hGsub K (mem_insert_self ..)
        exact ⟨B, hBG, hBK.trans (hKA'.trans hA'A)⟩
      · have hmem : A' ∈ F' :=
          mem_insert_of_mem (mem_sdiff.mpr ⟨hA'M, fun h ↦ hKA' (mem_filter.mp h).2⟩)
        obtain ⟨B, hBG, hBA'⟩ := hGsub A' hmem
        exact ⟨B, hBG, hBA'.trans hA'A⟩
    · let err :=
        univ.filter (fun c : V → Fin q ↦ colourful c K ∧ ∀ A ∈ FK, ¬ colourful c A)
      have hcov : gain F G q ⊆ gain F' G q ∪ err := by
        intro c hc
        obtain ⟨hGc, hnotF⟩ := (mem_filter.mp hc).2
        rw [mem_union]
        by_cases hF'c : accepts F' (colourful c)
        · right
          obtain ⟨A, hAF', hcol⟩ := hF'c
          rcases mem_insert.mp hAF' with rfl | hA'
          · exact mem_filter.mpr ⟨mem_univ _, hcol, fun B hB hBcol ↦
              hnotF ⟨B, hMsub (mem_filter.mp hB).1, hBcol⟩⟩
          · exact False.elim (hnotF ⟨A, hMsub (mem_sdiff.mp hA').1, hcol⟩)
        · left
          exact mem_filter.mpr ⟨mem_univ _, hGc, hF'c⟩
      have hstep : err.dens ≤ negCost w p q :=
        tau_error hq hw FK K (fun A hA ↦ (mem_filter.mp hA).2)
          (fun A hA ↦ hMw A (mem_filter.mp hA).1)
          (fun H hH ↦ by
            obtain ⟨A, hAM, hKA, hdisj⟩ := hKtau H hH
            exact ⟨A, mem_filter.mpr ⟨hAM, hKA⟩, hdisj⟩)
      calc
        (gain F G q).dens ≤ (gain F' G q ∪ err).dens := dens_le_dens hcov
        _ ≤ (gain F' G q).dens + err.dens := dens_union_le _ _
        _ ≤ (F'.card : ℚ≥0) * negCost w p q + negCost w p q := add_le_add hGe hstep
        _ = (F'.card + 1 : ℚ≥0) * negCost w p q := by ring
        _ ≤ (F.card : ℚ≥0) * negCost w p q := by gcongr; exact_mod_cast hsmall
termination_by F.card
decreasing_by exact Nat.lt_of_succ_le hsmall

/-- Sharp bound on the positive error of intersecting two `p`-compressed families `A, B` on a
grid `Fin s × Fin b`: every pair `(a, b)` with `|a ∪ b| > w` contributes `1 / b^(|a| + |b \ a|)`,
and the number of such pairs with `|a| = j, |b \ a| = d` is at most `(2p)^(j+d)`. -/
private def selected {s b : ℕ} (f : Fin s → Fin b) (A : Finset (Fin s × Fin b)) : Prop :=
  ∀ v ∈ A, f v.1 = v.2

private lemma selected_rare {s b w : ℕ} (hb : 0 < b) (A : Finset (Fin s × Fin b))
    (hA : w ≤ A.card) :
    (univ.filter (fun f : Fin s → Fin b ↦ selected f A)).dens ≤ 1 / (b : ℚ≥0) ^ w := by
  let E := univ.filter (fun f : Fin s → Fin b ↦ selected f A)
  by_cases hne : E.Nonempty
  · obtain ⟨f, hf⟩ := hne
    have hsel := (mem_filter.mp hf).2
    have hinj : Set.InjOn Prod.fst (A : Set (Fin s × Fin b)) := by
      intro x hx y hy he
      exact Prod.ext he ((hsel x hx).symm.trans ((congrArg f he).trans (hsel y hy)))
    have hh := dens_forced hb (A.image Prod.fst) E (by
      intro f hf g hg he
      funext i
      by_cases hi : i ∈ A.image Prod.fst
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
        exact ((mem_filter.mp hf).2 v hv).trans ((mem_filter.mp hg).2 v hv).symm
      · exact he i hi)
    apply (le_div_iff₀ (by positivity)).2
    rw [card_image_of_injOn hinj] at hh
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hb) hA)
      (by positivity)).trans hh
  · have he := not_nonempty_iff_eq_empty.mp hne
    change E.dens ≤ _
    simp [he]

private lemma card_compressed_of_card_eq {p : ℕ} (hp : 2 ≤ p) {F : Family V}
    (hc : IsCompressed p F) (j : ℕ) : (F.filter (·.card = j)).card ≤ (p - 1) ^ j := by
  by_contra hgt
  push Not at hgt
  let Fj := F.filter (·.card = j)
  have hanti : IsAnti Fj := fun A hA B hB hAB ↦
    hc.1 A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
  obtain ⟨K, hKnot, hKtau⟩ := exists_large_tau j p hp Fj hanti
    (fun A hA ↦ (mem_filter.mp hA).2.le) hgt
  have hKnotF : K ∉ F := by
    intro hKF
    obtain ⟨A, hAFj, hKA, _⟩ := hKtau ∅ (by simp; omega)
    have hEq := hc.1 K hKF A (mem_filter.mp hAFj).1 hKA
    exact hKnot (hEq ▸ hAFj)
  obtain ⟨H, hHp, hHit⟩ := hc.2 K hKnotF
  obtain ⟨A, hAFj, hKA, hdisj⟩ := hKtau H hHp
  exact hHit A (mem_filter.mp hAFj).1 hKA hdisj

private lemma card_compressed_sdiff_eq {p : ℕ} (hp : 2 ≤ p) {B : Family V}
    (hc : IsCompressed p B) (a S : Finset V) (hSa : S ⊆ a) (d : ℕ) :
    (B.filter (fun b ↦ b ∩ a = S ∧ (b \ a).card = d)).card ≤ (p - 1) ^ d := by
  let B0 := B.filter (fun b ↦ b ∩ a = S ∧ (b \ a).card = d)
  let B' : Family V := B0.image (fun b ↦ b \ S)
  have hba_eq : ∀ b ∈ B0, b \ a = b \ S ∧ S ⊆ b := by
    intro b hb
    have hba : b ∩ a = S := (mem_filter.mp hb).2.1
    refine ⟨?_, ?_⟩
    · ext x
      simp only [mem_sdiff]
      constructor
      · intro ⟨hxb, hxa⟩
        exact ⟨hxb, fun hxS ↦ hxa (hSa hxS)⟩
      · intro ⟨hxb, hxS⟩
        exact ⟨hxb, fun hxa ↦ hxS (hba ▸ mem_inter.mpr ⟨hxb, hxa⟩)⟩
    · rw [← hba]
      exact inter_subset_left
  have hinj : Set.InjOn (fun b : Finset V ↦ b \ S) (B0 : Set (Finset V)) := by
    intro b₁ hb₁ b₂ hb₂ hEq
    dsimp only at hEq
    have h1 := (hba_eq b₁ hb₁).2
    have h2 := (hba_eq b₂ hb₂).2
    rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, hEq]
  rw [← card_image_of_injOn hinj]
  change B'.card ≤ (p - 1) ^ d
  by_contra hgt
  push Not at hgt
  have hanti : IsAnti B' := by
    intro C₁ hC₁ C₂ hC₂ hsub
    obtain ⟨b₁, hb₁, rfl⟩ := mem_image.mp hC₁
    obtain ⟨b₂, hb₂, rfl⟩ := mem_image.mp hC₂
    have h1 := (hba_eq b₁ hb₁).2
    have h2 := (hba_eq b₂ hb₂).2
    have hbsub : b₁ ⊆ b₂ := by
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2]
      exact union_subset_union_left hsub
    rw [hc.1 b₁ (mem_filter.mp hb₁).1 b₂ (mem_filter.mp hb₂).1 hbsub]
  have hw : ∀ C ∈ B', C.card ≤ d := by
    intro C hC
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hC
    rw [← (hba_eq b hb).1]
    exact (mem_filter.mp hb).2.2.le
  obtain ⟨K', hK'not, hK'tau⟩ := exists_large_tau d p hp B' hanti hw hgt
  have hdisjKS : Disjoint K' S := by
    obtain ⟨C, hCB', hK'C, _⟩ := hK'tau ∅ (by simp; omega)
    obtain ⟨b, _, rfl⟩ := mem_image.mp hCB'
    exact Finset.disjoint_of_subset_left hK'C sdiff_disjoint
  let K := S ∪ K'
  have hKnotB : K ∉ B := by
    intro hKB
    obtain ⟨C, hCB', hK'C, _⟩ := hK'tau ∅ (by simp; omega)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hCB'
    have hKb : K ⊆ b := union_subset (hba_eq b hb).2 (hK'C.trans sdiff_subset)
    have hEq := hc.1 K hKB b (mem_filter.mp hb).1 hKb
    have hK'eq : b \ S = K' := by
      rw [← hEq]
      ext x
      simp only [K, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxS | hxK', hnotS⟩
        · exact (hnotS hxS).elim
        · exact hxK'
      · intro hxK'
        exact ⟨Or.inr hxK', Finset.disjoint_left.mp hdisjKS hxK'⟩
    exact hK'not (hK'eq ▸ hCB')
  obtain ⟨H, hHp, hHit⟩ := hc.2 K hKnotB
  obtain ⟨C, hCB', hK'C, hdisj⟩ := hK'tau H hHp
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hCB'
  have hKb : K ⊆ b := union_subset (hba_eq b hb).2 (hK'C.trans sdiff_subset)
  have hsdiff : b \ K = (b \ S) \ K' := by
    ext x
    simp only [K, mem_sdiff, mem_union, not_or]
    tauto
  exact hHit b (mem_filter.mp hb).1 hKb (hsdiff ▸ hdisj)

/-- Positive error of dropping sets of size `> w` from `{a ∪ b : a ∈ A, b ∈ B}` when both `A`
and `B` are `p`-compressed families of sets of size `≤ w` on `Fin s × Fin b`. -/
private lemma dropped_and_dens_le {s b w p : ℕ} (hb : 0 < b) (hp : 2 ≤ p)
    (h2pb : 2 * p ≤ b)
    (A B : Family (Fin s × Fin b))
    (hAc : IsCompressed p A) (hBc : IsCompressed p B)
    (hAw : ∀ a ∈ A, a.card ≤ w) (hBw : ∀ c ∈ B, c.card ≤ w) :
    let F := (A ×ˢ B).image (fun (a, c) ↦ a ∪ c)
    let dropped := F.filter (w < ·.card)
    (dropped.biUnion (fun U ↦ univ.filter (selected · U))).dens ≤
      ((w + 1) ^ 2 : ℚ≥0) * ((2 * p : ℚ≥0) / (b : ℚ≥0)) ^ (w + 1) := by
  intro F dropped
  let P := dropped.biUnion (fun U ↦ univ.filter (selected · U))
  let pairs := (A ×ˢ B).filter (fun ac ↦ w < (ac.1 ∪ ac.2).card)
  have hPsub : P ⊆ pairs.biUnion (fun ac ↦ univ.filter (selected · (ac.1 ∪ ac.2))) := by
    intro f hf
    obtain ⟨U, hU, hsel⟩ := mem_biUnion.mp hf
    obtain ⟨hUF, hUw⟩ := mem_filter.mp hU
    obtain ⟨ac, hac, rfl⟩ := mem_image.mp hUF
    exact mem_biUnion.mpr ⟨ac, mem_filter.mpr ⟨hac, hUw⟩, hsel⟩
  have hPdens :
      P.dens ≤ ∑ ac ∈ pairs, (1 : ℚ≥0) / (b : ℚ≥0) ^ (ac.1 ∪ ac.2).card := by
    calc
      P.dens ≤ (pairs.biUnion (fun ac ↦ univ.filter (selected · (ac.1 ∪ ac.2)))).dens :=
        dens_le_dens hPsub
      _ ≤ ∑ ac ∈ pairs, (univ.filter (selected · (ac.1 ∪ ac.2))).dens := by
        rw [dens]
        have hc := @Finset.card_biUnion_le _ _ _ pairs
          (fun ac ↦ univ.filter (selected · (ac.1 ∪ ac.2)))
        calc
          _ ≤ (∑ ac ∈ pairs, ((univ.filter (selected · (ac.1 ∪ ac.2))).card : ℚ≥0)) /
                Fintype.card (Fin s → Fin b) := by
            gcongr; exact_mod_cast hc
          _ = _ := by simp [dens, Finset.sum_div]
      _ ≤ _ := sum_le_sum fun ac _ ↦ selected_rare hb (ac.1 ∪ ac.2) le_rfl
  -- Group pairs by (j, d) = (|a|, |c \ a|) ∈ range (w + 1) ×ˢ range (w + 1)
  let JD := (range (w + 1) ×ˢ range (w + 1)).filter (fun jd ↦ w < jd.1 + jd.2)
  have hmaps : ∀ ac ∈ pairs, (ac.1.card, (ac.2 \ ac.1).card) ∈ JD := by
    intro ⟨a, c⟩ hac
    obtain ⟨hab, hgt⟩ := mem_filter.mp hac
    obtain ⟨haA, hcB⟩ := mem_product.mp hab
    have hcard_eq : (a ∪ c).card = a.card + (c \ a).card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
    refine mem_filter.mpr ⟨mk_mem_product (mem_range.mpr (Nat.lt_succ_of_le (hAw a haA)))
      (mem_range.mpr (Nat.lt_succ_of_le ((card_le_card sdiff_subset).trans (hBw c hcB)))),
      hcard_eq ▸ hgt⟩
  have hfiber : ∀ jd ∈ JD,
      ∑ ac ∈ pairs.filter (fun ac ↦ (ac.1.card, (ac.2 \ ac.1).card) = jd),
        (1 : ℚ≥0) / (b : ℚ≥0) ^ (ac.1 ∪ ac.2).card ≤
      ((2 * p : ℚ≥0) / (b : ℚ≥0)) ^ (w + 1) := by
    intro ⟨j, d⟩ hjd
    have hjw : w + 1 ≤ j + d := (mem_filter.mp hjd).2
    let fib := pairs.filter (fun ac ↦ (ac.1.card, (ac.2 \ ac.1).card) = (j, d))
    have hfib_card : fib.card ≤ (2 * p) ^ (j + d) := by
      -- Bound fib.card by summing over a ∈ A_j and S ∈ a.powerset
      let Aj := A.filter (·.card = j)
      have hsub : fib ⊆ Aj.biUnion (fun a ↦
          a.powerset.biUnion (fun S ↦
            (B.filter (fun c ↦ c ∩ a = S ∧ (c \ a).card = d)).image (fun c ↦ (a, c)))) := by
        intro ⟨a, c⟩ hac
        obtain ⟨hpairs, hjdEq⟩ := mem_filter.mp hac
        have haA : a ∈ A := (mem_product.mp (mem_filter.mp hpairs).1).1
        have hcB : c ∈ B := (mem_product.mp (mem_filter.mp hpairs).1).2
        have hjEq : a.card = j := congrArg Prod.fst hjdEq
        have hdEq : (c \ a).card = d := congrArg Prod.snd hjdEq
        refine mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨haA, hjEq⟩,
          mem_biUnion.mpr ⟨c ∩ a, mem_powerset.mpr inter_subset_right,
            mem_image.mpr ⟨c, mem_filter.mpr ⟨hcB, rfl, hdEq⟩, rfl⟩⟩⟩
      calc
        fib.card ≤ ∑ a ∈ Aj, ∑ S ∈ a.powerset,
            ((B.filter (fun c ↦ c ∩ a = S ∧ (c \ a).card = d)).image
              (fun c ↦ (a, c))).card :=
          (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
        _ ≤ ∑ a ∈ Aj, ∑ S ∈ a.powerset, (p - 1) ^ d := by
          refine sum_le_sum fun a _ ↦ sum_le_sum fun S hS ↦ ?_
          exact card_image_le.trans (card_compressed_sdiff_eq hp hBc a S (mem_powerset.mp hS) d)
        _ = ∑ a ∈ Aj, 2 ^ j * (p - 1) ^ d := by
          refine sum_congr rfl fun a ha ↦ ?_
          rw [sum_const, card_powerset, (mem_filter.mp ha).2, smul_eq_mul]
        _ = Aj.card * (2 ^ j * (p - 1) ^ d) := by rw [sum_const, smul_eq_mul]
        _ ≤ (p - 1) ^ j * (2 ^ j * (p - 1) ^ d) :=
          Nat.mul_le_mul_right _ (card_compressed_of_card_eq hp hAc j)
        _ ≤ p ^ j * (2 ^ j * p ^ d) := by
          gcongr <;> exact Nat.sub_le p 1
        _ ≤ (2 * p) ^ (j + d) := by
          rw [pow_add, mul_pow, mul_pow]
          have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          nlinarith [Nat.zero_le (2 ^ j * p ^ j * p ^ d)]
    have hsum_eq : ∑ ac ∈ fib, (1 : ℚ≥0) / (b : ℚ≥0) ^ (ac.1 ∪ ac.2).card =
        (fib.card : ℚ≥0) / (b : ℚ≥0) ^ (j + d) := by
      have hconst : ∑ ac ∈ fib, (1 : ℚ≥0) / (b : ℚ≥0) ^ (ac.1 ∪ ac.2).card =
          ∑ _ac ∈ fib, (1 : ℚ≥0) / (b : ℚ≥0) ^ (j + d) := by
        refine sum_congr rfl fun ⟨a, c⟩ hac ↦ ?_
        have hjdEq := (mem_filter.mp hac).2
        have hcard_eq : (a ∪ c).card = j + d := by
          have hj1 : a.card = j := congrArg Prod.fst hjdEq
          have hd1 : (c \ a).card = d := congrArg Prod.snd hjdEq
          rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff_self_right,
            hj1, hd1]
        rw [hcard_eq]
      rw [hconst, sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum_eq]
    calc
      (fib.card : ℚ≥0) / (b : ℚ≥0) ^ (j + d)
        ≤ ((2 * p : ℚ≥0) ^ (j + d)) / (b : ℚ≥0) ^ (j + d) := by
          gcongr; exact_mod_cast hfib_card
      _ = ((2 * p : ℚ≥0) / (b : ℚ≥0)) ^ (j + d) := (div_pow ..).symm
      _ ≤ ((2 * p : ℚ≥0) / (b : ℚ≥0)) ^ (w + 1) := by
          apply pow_le_pow_of_le_one (by positivity) _ hjw
          exact (div_le_one (by positivity)).2 (by exact_mod_cast h2pb)
  calc
    P.dens ≤ ∑ ac ∈ pairs, (1 : ℚ≥0) / (b : ℚ≥0) ^ (ac.1 ∪ ac.2).card := hPdens
    _ = ∑ jd ∈ JD, ∑ ac ∈ pairs.filter (fun ac ↦ (ac.1.card, (ac.2 \ ac.1).card) = jd),
          (1 : ℚ≥0) / (b : ℚ≥0) ^ (ac.1 ∪ ac.2).card :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _jd ∈ JD, ((2 * p : ℚ≥0) / (b : ℚ≥0)) ^ (w + 1) := sum_le_sum hfiber
    _ = (JD.card : ℚ≥0) * ((2 * p : ℚ≥0) / (b : ℚ≥0)) ^ (w + 1) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((w + 1) ^ 2 : ℚ≥0) * ((2 * p : ℚ≥0) / (b : ℚ≥0)) ^ (w + 1) := by
        gcongr
        have hJD : JD.card ≤ (w + 1) ^ 2 := by
          calc JD.card ≤ (range (w + 1) ×ˢ range (w + 1)).card := card_filter_le ..
            _ = (w + 1) ^ 2 := by rw [card_product, card_range, sq]
        exact_mod_cast hJD

/-! ### Circuit approximation on the `(s, b)` grid -/

private abbrev GridVertex (s b : ℕ) := Fin s × Fin b
private abbrev GridPos (s b : ℕ) := Fin s → Fin b
private abbrev GridNeg (s b : ℕ) := GridVertex s b → Fin (s - 1)
private abbrev GridSample (s b : ℕ) := GridPos s b × GridNeg s b
private abbrev GridErrors (s b : ℕ) := Finset (GridSample s b)

private structure GridApprox (s b w p : ℕ) where
  terms : Family (GridVertex s b)
  comp : IsCompressed p terms
  narrow : ∀ A ∈ terms, A.card ≤ w

private def fits {s b : ℕ} (F : Family (GridVertex s b)) (z : GridSample s b)
    (P N : Prop) : Prop :=
  (P → accepts F (selected z.1)) ∧ (accepts F (colourful z.2) → N)

private def stepCostAB (s b w p : ℕ) : ℚ≥0 :=
  (((w + 1) ^ 2 : ℕ) : ℚ≥0) * ((2 * p : ℚ≥0) / (b : ℚ≥0)) ^ (w + 1) +
    ((((p - 1) ^ w + 1) ^ 2 : ℕ) : ℚ≥0) * negCost w p (s - 1)

private def combine (conj : Bool) (P Q : Prop) : Prop :=
  if conj then P ∧ Q else P ∨ Q

private lemma combine_mono (c : Bool) {P Q P' Q' : Prop} (hP : P → P') (hQ : Q → Q') :
    combine c P Q → combine c P' Q' := by
  cases c <;> simp only [combine, Bool.false_eq_true, ite_false, ite_true]
  · exact Or.imp hP hQ
  · exact And.imp hP hQ

private lemma binaryAB {s b w p : ℕ} (hs : 2 ≤ s) (hb : 0 < b) (hw : 1 ≤ w) (hp : 2 ≤ p)
    (h2pb : 2 * p ≤ b) (c : Bool) (A B : GridApprox s b w p) :
    ∃ (G : GridApprox s b w p) (E : GridErrors s b), E.dens ≤ stepCostAB s b w p ∧
      ∀ z ∉ E,
        fits G.terms z
          (combine c (accepts A.terms (selected z.1)) (accepts B.terms (selected z.1)))
          (combine c (accepts A.terms (colourful z.2)) (accepts B.terms (colourful z.2))) := by
  have hq : 0 < s - 1 := by omega
  let : Nonempty (GridVertex s b) := ⟨(⟨0, by omega⟩, ⟨0, hb⟩)⟩
  let : Nonempty (GridPos s b) := ⟨fun _ ↦ ⟨0, hb⟩⟩
  let : Nonempty (GridNeg s b) := ⟨fun _ ↦ ⟨0, hq⟩⟩
  have hAc : A.terms.card ≤ (p - 1) ^ w := isCompressed_card_le hp A.comp A.narrow
  have hBc : B.terms.card ≤ (p - 1) ^ w := isCompressed_card_le hp B.comp B.narrow
  cases c
  · -- OR gate: zero positive error!
    let F := A.terms ∪ B.terms
    have hFw : ∀ U ∈ F, U.card ≤ w := fun U hU ↦
      (mem_union.mp hU).elim (A.narrow U) (B.narrow U)
    obtain ⟨G, hGcomp, hGw, hGsub, hGerr⟩ := compress w p (s - 1) hq hw hp F hFw
    let E : GridErrors s b := univ ×ˢ gain F G (s - 1)
    refine ⟨⟨G, hGcomp, hGw⟩, E, ?_, ?_⟩
    · rw [dens_prod, dens_univ, one_mul]
      have hFcard : F.card ≤ ((p - 1) ^ w + 1) ^ 2 := by
        have h1 := card_union_le A.terms B.terms
        nlinarith
      have hle : (gain F G (s - 1)).dens ≤
          ((((p - 1) ^ w + 1) ^ 2 : ℕ) : ℚ≥0) * negCost w p (s - 1) :=
        hGerr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hFcard) (by positivity))
      exact hle.trans (le_add_of_nonneg_left (by positivity))
    · intro z hz
      have hnotN : z.2 ∉ gain F G (s - 1) := fun h ↦ hz (mk_mem_product (mem_univ _) h)
      constructor
      · intro hP
        have hFacc : accepts F (selected z.1) := by
          rcases hP with ⟨U, hU, hsU⟩ | ⟨U, hU, hsU⟩
          · exact ⟨U, mem_union_left _ hU, hsU⟩
          · exact ⟨U, mem_union_right _ hU, hsU⟩
        obtain ⟨U, hUF, hsU⟩ := hFacc
        obtain ⟨W, hWG, hWU⟩ := hGsub U hUF
        exact ⟨W, hWG, fun v hv ↦ hsU v (hWU hv)⟩
      · intro hGacc
        by_contra hnot
        apply hnotN (mem_filter.mpr ⟨mem_univ _, hGacc, ?_⟩)
        rintro ⟨U, hUF, hcU⟩
        rcases mem_union.mp hUF with hUA | hUB
        · exact hnot (Or.inl ⟨U, hUA, hcU⟩)
        · exact hnot (Or.inr ⟨U, hUB, hcU⟩)
  · -- AND gate: sharp positive error via dropped_and_dens_le!
    let F := (A.terms ×ˢ B.terms).image (fun (a, d) ↦ a ∪ d)
    let T := F.filter (·.card ≤ w)
    let dropped := F.filter (w < ·.card)
    obtain ⟨G, hGcomp, hGw, hGsub, hGerr⟩ :=
      compress w p (s - 1) hq hw hp T (fun U hU ↦ (mem_filter.mp hU).2)
    let P : Finset (GridPos s b) := dropped.biUnion (fun U ↦ univ.filter (selected · U))
    let N := gain T G (s - 1)
    let E : GridErrors s b := (P ×ˢ univ) ∪ (univ ×ˢ N)
    refine ⟨⟨G, hGcomp, hGw⟩, E, ?_, ?_⟩
    · have hPdens :
          P.dens ≤ ((w + 1) ^ 2 : ℚ≥0) * ((2 * p : ℚ≥0) / (b : ℚ≥0)) ^ (w + 1) :=
        dropped_and_dens_le hb hp h2pb A.terms B.terms A.comp B.comp A.narrow B.narrow
      have hTcard : T.card ≤ ((p - 1) ^ w + 1) ^ 2 := by
        have h1 : T.card ≤ F.card := card_filter_le ..
        have h2 : F.card ≤ A.terms.card * B.terms.card :=
          card_image_le.trans (by rw [card_product])
        have h3 : A.terms.card * B.terms.card ≤ (p - 1) ^ w * (p - 1) ^ w :=
          Nat.mul_le_mul hAc hBc
        nlinarith
      have hNdens : N.dens ≤ ((((p - 1) ^ w + 1) ^ 2 : ℕ) : ℚ≥0) * negCost w p (s - 1) :=
        hGerr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) (by positivity))
      calc
        E.dens ≤ (P ×ˢ univ).dens + (univ ×ˢ N).dens := dens_union_le _ _
        _ = P.dens + N.dens := by
          rw [dens_prod, dens_prod, dens_univ, dens_univ, mul_one, one_mul]
        _ ≤ stepCostAB s b w p := by
          dsimp [stepCostAB]
          exact add_le_add (by exact_mod_cast hPdens) hNdens
    · intro z hz
      have hnotP : z.1 ∉ P := fun h ↦ hz (mem_union_left _ (mk_mem_product h (mem_univ _)))
      have hnotN : z.2 ∉ N := fun h ↦ hz (mem_union_right _ (mk_mem_product (mem_univ _) h))
      constructor
      · rintro ⟨⟨a, ha, hsa⟩, ⟨d, hd, hsd⟩⟩
        have hUmem : a ∪ d ∈ F := mem_image.mpr ⟨(a, d), mk_mem_product ha hd, rfl⟩
        have hUsel : selected z.1 (a ∪ d) := fun v hv ↦ (mem_union.mp hv).elim (hsa v) (hsd v)
        have hUw : (a ∪ d).card ≤ w := by
          by_contra hgt
          push Not at hgt
          exact hnotP (mem_biUnion.mpr ⟨a ∪ d, mem_filter.mpr ⟨hUmem, hgt⟩,
            mem_filter.mpr ⟨mem_univ _, hUsel⟩⟩)
        obtain ⟨W, hWG, hWU⟩ := hGsub (a ∪ d) (mem_filter.mpr ⟨hUmem, hUw⟩)
        exact ⟨W, hWG, fun v hv ↦ hUsel v (hWU hv)⟩
      · intro hGacc
        have hTacc : accepts T (colourful z.2) := by
          by_contra hnotT
          exact hnotN (mem_filter.mpr ⟨mem_univ _, hGacc, hnotT⟩)
        obtain ⟨U, hUT, hUcol⟩ := hTacc
        obtain ⟨⟨a, d⟩, had, rfl⟩ := mem_image.mp (mem_filter.mp hUT).1
        exact ⟨⟨a, (mem_product.mp had).1, hUcol.mono (by exact_mod_cast subset_union_left)⟩,
          ⟨d, (mem_product.mp had).2, hUcol.mono (by exact_mod_cast subset_union_right)⟩⟩

private def constantAB {s b w p : ℕ} (hp : 0 < p) (c : Bool) : GridApprox s b w p where
  terms := if c then {∅} else ∅
  comp := by
    cases c
    · exact ⟨fun _ h ↦ by simp at h,
        fun K _ ↦ ⟨∅, by simpa using hp, fun _ h ↦ by simp at h⟩⟩
    · refine ⟨fun A hA B hB _ ↦ by simp_all,
        fun K hKnot ↦ ⟨∅, by simpa using hp, fun A hA hKA ↦ ?_⟩⟩
      simp only [ite_true, mem_singleton] at hA hKnot
      subst hA
      exact (hKnot (subset_empty.mp hKA)).elim
  narrow := by cases c <;> simp

private lemma constantAB_fits {s b w p : ℕ} (hp : 0 < p) (c : Bool) (z : GridSample s b) :
    fits (constantAB (s := s) (b := b) (w := w) (p := p) hp c).terms z (c = true) (c = true) := by
  cases c <;> simp [fits, constantAB, accepts, selected, colourful]

private def aggregate (c : Bool) (J : Finset ℕ) (P : ℕ → Prop) : Prop :=
  if c then ∀ j ∈ J, P j else ∃ j ∈ J, P j

private lemma aggregate_mono (c : Bool) (J : Finset ℕ) {P Q : ℕ → Prop}
    (h : ∀ j ∈ J, P j → Q j) : aggregate c J P → aggregate c J Q := by
  cases c
  · exact fun ⟨j, hj, hP⟩ ↦ ⟨j, hj, h j hj hP⟩
  · exact fun hP j hj ↦ h j hj (hP j hj)

private lemma aggregate_insert (c : Bool) (j : ℕ) (J : Finset ℕ) (P : ℕ → Prop) :
    aggregate c (insert j J) P ↔ combine c (P j) (aggregate c J P) := by
  cases c <;> simp [aggregate, combine]

private lemma foldApproxAB {s b w p : ℕ} (hs : 2 ≤ s) (hb : 0 < b) (hw : 1 ≤ w) (hp : 2 ≤ p)
    (h2pb : 2 * p ≤ b) (c : Bool) (J : Finset ℕ) (A : ℕ → GridApprox s b w p) :
    ∃ (G : GridApprox s b w p) (E : GridErrors s b), E.dens ≤ J.card * stepCostAB s b w p ∧
      ∀ z ∉ E,
        fits G.terms z
          (aggregate c J (fun j ↦ accepts (A j).terms (selected z.1)))
          (aggregate c J (fun j ↦ accepts (A j).terms (colourful z.2))) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨constantAB (by omega) c, ∅, by simp, fun z _ ↦ ?_⟩
    have h := constantAB_fits (s := s) (b := b) (w := w) (p := p) (by omega) c z
    cases c <;> simpa [aggregate] using h
  | insert j J hj ih =>
    obtain ⟨B, E, he, hb'⟩ := ih
    obtain ⟨G, D, hd, hg⟩ := binaryAB hs hb hw hp h2pb c (A j) B
    refine ⟨G, E ∪ D, ?_, fun z hz ↦ ?_⟩
    · apply (dens_union_le _ _).trans ((add_le_add he hd).trans ?_)
      rw [card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    · rw [mem_union, not_or] at hz
      simp_rw [aggregate_insert]
      exact ⟨(hg z hz.2).1 ∘ combine_mono c id (hb' z hz.1).1,
        combine_mono c id (hb' z hz.1).2 ∘ (hg z hz.2).2⟩

private def fanGate {m : ℕ} (c : Bool) (l : List ℕ) : ACGate m :=
  if c then .andGate l else .orGate l

private lemma fanGate_value {m : ℕ} (c : Bool) (l : List ℕ) (v : List Bool)
    (a : Fin m → Bool) :
    gateValue v a (fanGate c l) = true ↔ aggregate c l.toFinset (fun j ↦ v.getD j false) := by
  cases c <;> simp [fanGate, gateValue, aggregate]

private lemma approxCircuitAB {m s b w p : ℕ} (hs : 2 ≤ s) (hb : 0 < b) (hw : 1 ≤ w)
    (hp : 2 ≤ p)
    (h2pb : 2 * p ≤ b)
    (pa : GridPos s b → Fin m → Bool) (na : GridNeg s b → Fin m → Bool)
    (input : Fin m → GridApprox s b w p)
    (hi : ∀ i (z : GridSample s b), fits (input i).terms z (pa z.1 i) (na z.2 i))
    (C : List (ACGate m)) (hwf : WellFormedCircuit C) (hm : IsMonotoneCircuit C) :
    ∃ (A : ℕ → GridApprox s b w p) (E : GridErrors s b),
      E.dens ≤ (C.length : ℚ≥0) ^ 2 * stepCostAB s b w p ∧
      ∀ z ∉ E, ∀ j < C.length, fits (A j).terms z
        ((circuitEval C (pa z.1)).getD j false) ((circuitEval C (na z.2)).getD j false) := by
  induction C using List.reverseRecOn with
  | nil => exact ⟨fun _ ↦ constantAB (by omega) false, ∅, by simp, by simp⟩
  | append_singleton C g ih =>
    have hwfC : WellFormedCircuit C := by
      intro j hj
      have h := hwf j (by simp; omega)
      rwa [List.getElem_append_left hj] at h
    have hmC : IsMonotoneCircuit C := fun h hh ↦ hm h (by simp [hh])
    obtain ⟨A, E, hE, hA⟩ := ih hwfC hmC
    have hpred (j : ℕ) (hj : j ∈ gateInputs g) : j < C.length := by
      apply hwf C.length (by simp)
      simpa using hj
    have hfan (c : Bool) (l : List ℕ) (h : g = fanGate c l) :
        ∃ (G : GridApprox s b w p) (D : GridErrors s b),
          D.dens ≤ C.length * stepCostAB s b w p ∧
          ∀ z ∉ E ∪ D, fits G.terms z (gateValue (circuitEval C (pa z.1)) (pa z.1) g)
            (gateValue (circuitEval C (na z.2)) (na z.2) g) := by
      have hre (j : ℕ) (hj : j ∈ l.toFinset) : j < C.length := by
        apply hpred j
        cases c <;> simpa [h, fanGate, gateInputs] using hj
      obtain ⟨G, D, hd, hg⟩ := foldApproxAB hs hb hw hp h2pb c l.toFinset A
      refine ⟨G, D, hd.trans ?_, fun z hz ↦ ?_⟩
      · have : l.toFinset ⊆ range C.length := fun j hj ↦ mem_range.mpr (hre j hj)
        gcongr
        simpa using card_le_card this
      · rw [mem_union, not_or] at hz
        simp only [fits, h, fanGate_value]
        exact ⟨(hg z hz.2).1 ∘ aggregate_mono _ _ (fun j hj ↦ (hA z hz.1 j (hre j hj)).1),
          aggregate_mono _ _ (fun j hj ↦ (hA z hz.1 j (hre j hj)).2) ∘ (hg z hz.2).2⟩
    have hgate : ∃ (G : GridApprox s b w p) (D : GridErrors s b),
        D.dens ≤ C.length * stepCostAB s b w p ∧
        ∀ z ∉ E ∪ D, fits G.terms z (gateValue (circuitEval C (pa z.1)) (pa z.1) g)
          (gateValue (circuitEval C (na z.2)) (na z.2) g) := by
      have hg := hm g (List.mem_append_right _ (List.mem_singleton_self _))
      cases g with
      | var i => exact ⟨input i, ∅, by simp, fun z _ ↦ hi i z⟩
      | andGate l => exact hfan true l rfl
      | orGate l => exact hfan false l rfl
      | const | notGate | modGate => exact hg.elim
    obtain ⟨G, D, hd, hG⟩ := hgate
    refine ⟨Function.update A C.length G, E ∪ D, ?_, ?_⟩
    · apply (dens_union_le _ _).trans ((add_le_add hE hd).trans ?_)
      rw [← add_mul]
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show C.length ^ 2 + C.length ≤ (C.length + 1) ^ 2 by nlinarith)
    · intro z hz j hj
      rw [circuitEval_append_singleton, circuitEval_append_singleton]
      have hlt : j ≤ C.length := by simpa using hj
      rcases hlt.lt_or_eq with hj | rfl
      · rw [Function.update_of_ne hj.ne, List.getD_append _ _ _ _ (by simpa),
            List.getD_append _ _ _ _ (by simpa)]
        exact hA z (fun h ↦ hz (mem_union_left _ h)) j hj
      · rw [Function.update_self, List.getD_append_right _ _ _ _ (by simp),
            List.getD_append_right _ _ _ _ (by simp)]
        simpa [length_circuitEval] using hG z hz

/-! ### Embedding the `(s, b)` grid into `n` vertices (`s * b ≤ n`) -/

private def gridEdge {n s b : ℕ} (i : Fin (n * n)) : Family (GridVertex s b) :=
  let u := i.val / n
  let v := i.val % n
  if hu : u < s * b then
    if hv : v < s * b then
      if hb : 0 < b then
        {{(⟨u / b, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, ⟨u % b, Nat.mod_lt u hb⟩),
          (⟨v / b, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, ⟨v % b, Nat.mod_lt v hb⟩)}}
      else ∅
    else ∅
  else ∅

private noncomputable def gridMatrix {n s b : ℕ} (test : Finset (GridVertex s b) → Prop) :
    List Bool :=
  List.ofFn (fun i : Fin (n * n) ↦ decide (accepts (gridEdge (n := n) (s := s) (b := b) i) test))

private lemma gridMatrix_get {n s b : ℕ} (test : Finset (GridVertex s b) → Prop)
    (i : Fin (n * n)) :
    (gridMatrix (n := n) (s := s) (b := b) test).getD i.val false = true ↔
      accepts (gridEdge (n := n) (s := s) (b := b) i) test := by
  rw [List.getD_eq_getElem _ _ (by simpa only [gridMatrix, List.length_ofFn] using i.isLt)]
  simp only [gridMatrix, List.getElem_ofFn, Fin.eta, decide_eq_true_eq]

private lemma gridPos_clique {n s b : ℕ} (hb : 0 < b) (hsb : s * b ≤ n) (f : GridPos s b) :
    cliqueOfSize n s (gridMatrix (n := n) (s := s) (b := b) (selected f)) := by
  let v : Fin s → ℕ := fun i ↦ i.val * b + (f i).val
  have hv_lt_sb : ∀ i : Fin s, v i < s * b := by
    intro i
    have h1 : (i.val + 1) * b ≤ s * b := Nat.mul_le_mul_right b i.isLt
    have h2 : (f i).val < b := (f i).isLt
    dsimp [v]
    nlinarith
  have hv_div : ∀ i : Fin s, v i / b = i.val := by
    intro i
    dsimp [v]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (f i).isLt, zero_add]
  have hv_mod : ∀ i : Fin s, v i % b = (f i).val := by
    intro i
    dsimp [v]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (f i).isLt]
  have hinj : Function.Injective v := by
    intro i j hij
    exact Fin.ext (by rw [← hv_div i, hij, hv_div j])
  refine ⟨univ.image v, ?_, ?_, ?_⟩
  · simp [card_image_of_injective _ hinj]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact (hv_lt_sb i).trans_le hsb
  · intro x hx y hy _
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    have hn_pos : 0 < n := (hv_lt_sb i).trans_le hsb |>.trans_le' (Nat.zero_le _)
    have hidx_lt : v i * n + v j < n * n := by
      have hvi : v i < n := (hv_lt_sb i).trans_le hsb
      have hvj : v j < n := (hv_lt_sb j).trans_le hsb
      have : (v i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hvi
      nlinarith
    let idx : Fin (n * n) := ⟨v i * n + v j, hidx_lt⟩
    change (gridMatrix (n := n) (s := s) (b := b) (selected f)).getD idx.val false = true
    rw [gridMatrix_get]
    have hdiv : idx.val / n = v i := by
      dsimp [idx]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos,
        Nat.div_eq_of_lt ((hv_lt_sb j).trans_le hsb), zero_add]
    have hmod : idx.val % n = v j := by
      dsimp [idx]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt ((hv_lt_sb j).trans_le hsb)]
    simp only [gridEdge, hdiv, hmod, dite_eq_left, hv_lt_sb i, hv_lt_sb j, hb,
      accepts, mem_singleton, exists_eq_left]
    intro w hw
    rcases mem_insert.mp hw with rfl | hw'
    · exact Fin.ext (by simp [hv_div i, hv_mod i])
    · rw [mem_singleton.mp hw']
      exact Fin.ext (by simp [hv_div j, hv_mod j])

private lemma gridNeg_not_clique {n s b : ℕ} (hs : 2 ≤ s) (hb : 0 < b) (c : GridNeg s b) :
    ¬ cliqueOfSize n s (gridMatrix (n := n) (s := s) (b := b) (colourful c)) := by
  rintro ⟨S, hSc, hSn, hcl⟩
  have hn_pos : 0 < n := by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
    exact Nat.pos_of_ne_zero (by have := hSn a ha; omega)
  have hS_lt_sb : ∀ a ∈ S, a < s * b := by
    intro a ha
    obtain ⟨a', ha', hne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) a
    have hidx_lt : a * n + a' < n * n := by
      have ha_n := hSn a ha
      have ha'_n := hSn a' ha'
      have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right n ha_n
      nlinarith
    have hbit := hcl a ha a' ha' (Ne.symm hne)
    let idx : Fin (n * n) := ⟨a * n + a', hidx_lt⟩
    have hacc := (gridMatrix_get (n := n) (s := s) (b := b) (colourful c) idx).mp hbit
    have hdiv : idx.val / n = a := by
      dsimp [idx]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt (hSn a' ha'), zero_add]
    by_contra hge
    simp only [gridEdge, hdiv, hge, dite_false, accepts, notMem_empty, false_and,
      exists_false] at hacc
  let toV (a : ↥S) : GridVertex s b :=
    (⟨a.val / b, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS_lt_sb a a.property)⟩,
      ⟨a.val % b, Nat.mod_lt a.val hb⟩)
  have htoV_inj : Function.Injective toV := by
    intro a₁ a₂ hEq
    have hq : a₁.val / b = a₂.val / b := congrArg (fun x ↦ x.1.val) hEq
    have hr : a₁.val % b = a₂.val % b := congrArg (fun x ↦ x.2.val) hEq
    apply Subtype.ext
    calc a₁.val = b * (a₁.val / b) + a₁.val % b := (Nat.div_add_mod _ _).symm
      _ = b * (a₂.val / b) + a₂.val % b := by rw [hq, hr]
      _ = a₂.val := Nat.div_add_mod _ _
  have hcol_inj : Function.Injective (fun a : ↥S ↦ c (toV a)) := by
    intro a₁ a₂ hEq
    by_contra hne
    have hval_ne : a₁.val ≠ a₂.val := fun h ↦ hne (Subtype.ext h)
    have hidx_lt : a₁.val * n + a₂.val < n * n := by
      have h1 := hSn a₁ a₁.property
      have h2 := hSn a₂ a₂.property
      have : (a₁.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n h1
      nlinarith
    let idx : Fin (n * n) := ⟨a₁.val * n + a₂.val, hidx_lt⟩
    have hbit := hcl a₁ a₁.property a₂ a₂.property hval_ne
    have hacc := (gridMatrix_get (n := n) (s := s) (b := b) (colourful c) idx).mp hbit
    have hdiv : idx.val / n = a₁.val := by
      dsimp [idx]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos,
        Nat.div_eq_of_lt (hSn a₂ a₂.property), zero_add]
    have hmod : idx.val % n = a₂.val := by
      dsimp [idx]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hSn a₂ a₂.property)]
    simp only [gridEdge, hdiv, hmod, hS_lt_sb a₁ a₁.property,
      hS_lt_sb a₂ a₂.property, hb, dite_true, accepts, mem_singleton, exists_eq_left] at hacc
    have hvEq : toV a₁ = toV a₂ := hacc (mem_insert_self ..)
      (mem_insert_of_mem (mem_singleton_self _)) hEq
    exact hne (htoV_inj hvEq)
  have hcard := Fintype.card_le_of_injective _ hcol_inj
  simp only [Fintype.card_coe, Fintype.card_fin, hSc] at hcard
  omega

private def inputApproxAB {n s b w p : ℕ} (hw : 2 ≤ w) (hp : 2 ≤ p)
    (i : Fin (n * n)) : GridApprox s b w p where
  terms := gridEdge i
  comp := by
    dsimp [gridEdge]
    split_ifs with hu hv hb
    · let S0 : Finset (GridVertex s b) :=
        {(⟨i.val / n / b, Nat.div_lt_of_lt_mul (mul_comm s b ▸ hu)⟩,
          ⟨i.val / n % b, Nat.mod_lt _ hb⟩),
         (⟨i.val % n / b, Nat.div_lt_of_lt_mul (mul_comm s b ▸ hv)⟩,
          ⟨i.val % n % b, Nat.mod_lt _ hb⟩)}
      change IsCompressed p {S0}
      refine ⟨fun A hA B hB _ ↦ by simp_all, fun K hKnot ↦ ?_⟩
      by_cases hKsub : K ⊆ S0
      · have hne : (S0 \ K).Nonempty := by
          rw [sdiff_nonempty]
          intro hsub
          exact hKnot (mem_singleton.mpr (Subset.antisymm hKsub hsub))
        obtain ⟨x, hx⟩ := hne
        refine ⟨{x}, by simpa using (show 1 < p by omega), fun A hA _ hdisj ↦ ?_⟩
        rw [mem_singleton.mp hA] at hdisj
        exact (Finset.disjoint_left.mp hdisj hx) (mem_singleton_self x)
      · exact ⟨∅, by simp; omega, fun A hA hKA _ ↦ hKsub (mem_singleton.mp hA ▸ hKA)⟩
    all_goals
      exact ⟨fun _ h ↦ by simp at h,
        fun _ _ ↦ ⟨∅, by simp; omega, fun _ h ↦ by simp at h⟩⟩
  narrow := by
    dsimp [gridEdge]
    split_ifs
    · intro A hA
      rw [mem_singleton.mp hA]
      exact (card_insert_le ..).trans (by simpa only [card_singleton] using hw)
    all_goals simp

private lemma input_fitsAB {n s b w p : ℕ} (hw : 2 ≤ w) (hp : 2 ≤ p) (i : Fin (n * n))
    (z : GridSample s b) :
    fits (inputApproxAB (n := n) (s := s) (b := b) hw hp i).terms z
      ((gridMatrix (n := n) (s := s) (b := b) (selected z.1)).getD i.val false)
      ((gridMatrix (n := n) (s := s) (b := b) (colourful z.2)).getD i.val false) := by
  simp only [fits, gridMatrix_get, inputApproxAB]
  exact ⟨id, id⟩

private lemma collision_bound_ab {s b w : ℕ} (hs : 2 ≤ s) (hb : 0 < b) (hw0 : 0 < w)
    (A : Finset (GridVertex s b)) (hA : A.card ≤ w) :
    (univ.filter (fun c : GridNeg s b ↦ ¬ colourful c A)).dens ≤
      (w * w : ℕ) / ((s - 1 : ℕ) : ℚ≥0) := by
  let : Nonempty (GridVertex s b) := ⟨(⟨0, by omega⟩, ⟨0, hb⟩)⟩
  have h := tau_error (q := s - 1) (w := w) (p := 1) (by omega) hw0 {A} ∅
    (by simp) (by simpa using hA)
    (fun H hH ↦ ⟨A, mem_singleton_self A, by simp [card_eq_zero.mp (by omega : H.card = 0)]⟩)
  convert h using 1
  · congr 1
    ext c
    rw [mem_filter, mem_filter]
    simp [colourful]
  · simp

private lemma output_obstruction_ab {s b w p : ℕ} (hs : 2 ≤ s) (hb : 0 < b) (hw : 1 ≤ w)
    (ht : 2 * (w * w) < s - 1) (A : GridApprox s b w p)
    (E : GridErrors s b) (he : E.dens < 1 / 2)
    (h : ∀ z ∉ E, fits A.terms z True False) : False := by
  have hq : 0 < s - 1 := by omega
  let : NeZero (s - 1) := ⟨hq.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  obtain ⟨z, hz⟩ : ∃ z : GridSample s b, z ∉ E := by
    by_contra hall
    push Not at hall
    have hu : E = univ := eq_univ_of_forall hall
    simp [hu] at he
    norm_num at he
  obtain ⟨U, hU, -⟩ := (h z hz).1 trivial
  let bad := univ.filter (fun c : GridNeg s b ↦ ¬ colourful c U)
  have hbad : bad.dens < 1 / 2 := (collision_bound_ab hs hb hw U (A.narrow U hU)).trans_lt (by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast ht)
  have hcover : univ ⊆ E ∪ (univ ×ˢ bad) := by
    intro z' _
    by_cases hz' : z' ∈ E
    · exact mem_union_left _ hz'
    · exact mem_union_right _ (mk_mem_product (mem_univ _) (mem_filter.mpr ⟨mem_univ _,
        fun hc ↦ (h z' hz').2 ⟨U, hU, hc⟩⟩))
  have hh := (dens_le_dens hcover).trans (dens_union_le _ _)
  rw [dens_univ, dens_prod, dens_univ, one_mul] at hh
  have := lt_of_le_of_lt hh (add_lt_add he hbad)
  norm_num at this

private lemma output_getD_ab (l : List Bool) :
    l.getD (l.length - 1) false = true ↔ l.getLast? = some true := by
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  cases l[l.length - 1]? <;> simp

private lemma error_is_large_ab {n s b w p : ℕ} (hs : 2 ≤ s) (hb : 0 < b) (hsb : s * b ≤ n)
    (hw : 2 ≤ w) (hp : 2 ≤ p) (h2pb : 2 * p ≤ b) (ht : 2 * (w * w) < s - 1)
    (C : List (ACGate (n * n))) (hwf : WellFormedCircuit C) (hm : IsMonotoneCircuit C)
    (correct : ∀ x : List Bool, x.length = n * n →
      ((circuitEval C (fun i ↦ x.getD (i : ℕ) false)).getLast? = some true ↔
        cliqueOfSize n s x)) :
    1 / 2 ≤ (C.length : ℚ≥0) ^ 2 * stepCostAB s b w p := by
  by_contra herr
  push Not at herr
  let pa (f : GridPos s b) (i : Fin (n * n)) :=
    (gridMatrix (n := n) (s := s) (b := b) (selected f)).getD i.val false
  let na (c : GridNeg s b) (i : Fin (n * n)) :=
    (gridMatrix (n := n) (s := s) (b := b) (colourful c)).getD i.val false
  have pos (f : GridPos s b) : (circuitEval C (pa f)).getLast? = some true :=
    (correct _ (List.length_ofFn ..)).2 (gridPos_clique hb hsb f)
  have neg (c : GridNeg s b) : (circuitEval C (na c)).getLast? ≠ some true :=
    fun h ↦ gridNeg_not_clique hs hb c ((correct _ (List.length_ofFn ..)).1 h)
  have hC : C ≠ [] := by
    intro hem
    have hp0 := pos (fun _ ↦ ⟨0, hb⟩)
    simp [hem, circuitEval] at hp0
  obtain ⟨A, E, he, hA⟩ := approxCircuitAB hs hb (by omega) hp h2pb pa na
    (inputApproxAB hw hp) (input_fitsAB hw hp) C hwf hm
  apply output_obstruction_ab hs hb (by omega) ht (A (C.length - 1)) E (he.trans_lt herr)
  intro z hz
  have hl : C.length - 1 < C.length := by have := List.length_pos_iff.mpr hC; omega
  have hg := hA z hz (C.length - 1) hl
  have hout (a) := output_getD_ab (circuitEval C a)
  simp only [length_circuitEval] at hout
  exact ⟨fun _ ↦ hg.1 ((hout _).2 (pos z.1)), fun hn ↦ neg z.2 ((hout _).1 (hg.2 hn))⟩

/-! ### Quantitative parameter calibration for `alon_boppana_monotone_clique` -/

private lemma stepCostAB_cast (s b w p : ℕ) :
    (stepCostAB s b w p : ℝ) =
      (((w + 1) ^ 2 : ℕ) : ℝ) * ((2 * p : ℝ) / (b : ℝ)) ^ (w + 1) +
      ((((p - 1) ^ w + 1) ^ 2 : ℕ) : ℝ) * (negCost w p (s - 1) : ℝ) := by
  simp only [stepCostAB, NNRat.cast_add, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div,
    NNRat.cast_natCast, NNRat.cast_ofNat]

private lemma stepCostAB_neg_le {n s w p : ℕ} (hn_ge : (2 : ℝ) ≤ (n : ℝ)) (hs : 2 ≤ s)
    (hp_le_n : (p : ℝ) ≤ (n : ℝ)) (h16w2 : 16 * (w * w) ≤ s - 1)
    (hexp_cmp : (2 * w : ℝ) * Real.logb 2 n + (w : ℝ) + 2 ≤ 4 * (p : ℝ)) :
    ((((p - 1) ^ w + 1) ^ 2 : ℕ) : ℝ) * (negCost w p (s - 1) : ℝ) ≤ (1 / 2 : ℝ) ^ w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcap_le : ((((p - 1) ^ w + 1) ^ 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (2 * w) := by
    have hp1 : ((p - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      linarith
    have hpow : ((p - 1 : ℕ) : ℝ) ^ w ≤ (n : ℝ) ^ w :=
      pow_le_pow_left₀ (by positivity) hp1 w
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ w := one_le_pow₀ (by linarith)
    push_cast
    rw [show (n : ℝ) ^ (2 * w) = ((n : ℝ) ^ w) ^ 2 by rw [mul_comm, pow_mul]]
    nlinarith [show (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ w by positivity]
  have hneg_le : (negCost w p (s - 1) : ℝ) ≤ (1 / 16 : ℝ) ^ p := by
    simp only [negCost, NNRat.cast_div, NNRat.cast_pow, NNRat.cast_natCast]
    rw [← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < s - 1 by omega))]
    have h16' : (16 * (w * w) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast h16w2
    push_cast at h16' ⊢
    linarith
  have hn_rpow : (n : ℝ) ^ (2 * w) = (2 : ℝ) ^ ((2 * w : ℝ) * Real.logb 2 n) := by
    conv_lhs =>
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hn_pos,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hpow2 : 4 * (n : ℝ) ^ (2 * w) * (1 / 16 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ w := by
    rw [hn_rpow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num),
      show (1 / 16 : ℝ) ^ p = ((2 : ℝ) ^ (4 * (p : ℝ)))⁻¹ by
        rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, inv_pow, ← pow_mul,
          ← Real.rpow_natCast]; push_cast; rfl,
      show (1 / 2 : ℝ) ^ w = ((2 : ℝ) ^ (w : ℝ))⁻¹ by
        rw [one_div, inv_pow, ← Real.rpow_natCast]]
    rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _),
      mul_comm ((2 : ℝ) ^ (w : ℝ))⁻¹, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    ((((p - 1) ^ w + 1) ^ 2 : ℕ) : ℝ) * (negCost w p (s - 1) : ℝ)
      ≤ 4 * (n : ℝ) ^ (2 * w) * (1 / 16 : ℝ) ^ p :=
        mul_le_mul hcap_le hneg_le (by positivity) (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ w := hpow2

private lemma exp_bound_ab (w : ℕ) (L : ℝ) (hw_gt : L / 10 - 1 < (w : ℝ)) (hL_ge : 100 ≤ L)
    (hlog2_gt : (1 / 2 : ℝ) < Real.log 2) :
    2 * (1 / 2 : ℝ) ^ w * Real.exp (2 * ((1 / 100 : ℝ) * L)) < 1 / 2 := by
  have h2w : (1 / 2 : ℝ) ^ w = Real.exp (-(w : ℝ) * Real.log 2) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
      ← Real.exp_neg]
    congr 1; ring
  have h4 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
    conv_lhs =>
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    push_cast; ring_nf
  rw [h2w, mul_assoc, ← Real.exp_add]
  have hlt1 : 4 * Real.exp (-(w : ℝ) * Real.log 2 + 2 * ((1 / 100 : ℝ) * L)) < 1 := by
    rw [h4, ← Real.exp_add, Real.exp_lt_one_iff]
    nlinarith
  linarith

private lemma stepCostAB_pos_le {b w p : ℕ} (hb_pos : 0 < b) (hw_ge10 : 10 ≤ w)
    (h8p_le_b : 8 * p ≤ b) :
    (((w + 1) ^ 2 : ℕ) : ℝ) * ((2 * p : ℝ) / (b : ℝ)) ^ (w + 1) ≤ (1 / 2 : ℝ) ^ w := by
  have hrat : (2 * p : ℝ) / (b : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by exact_mod_cast hb_pos)]
    have : (8 * p : ℝ) ≤ (b : ℝ) := by exact_mod_cast h8p_le_b
    linarith
  have hpoly : ∀ m : ℕ, 10 ≤ m → (m + 1) ^ 2 ≤ 2 ^ (m + 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
      calc (k + 1 + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 := hstep
        _ ≤ 2 * 2 ^ (k + 2) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 2) := by
            conv_rhs => rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
  have hpoly' : (((w + 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (w + 2) := by
    exact_mod_cast hpoly w hw_ge10
  calc
    (((w + 1) ^ 2 : ℕ) : ℝ) * ((2 * p : ℝ) / (b : ℝ)) ^ (w + 1)
      ≤ (2 : ℝ) ^ (w + 2) * (1 / 4 : ℝ) ^ (w + 1) := by gcongr
    _ = (1 / 2 : ℝ) ^ w := by
        have h1 : (2 : ℝ) ^ (w + 2) = (2 : ℝ) ^ w * 4 := by rw [pow_add]; norm_num
        have h2 : (1 / 4 : ℝ) ^ (w + 1) = ((1 / 2 : ℝ) ^ w) ^ 2 * (1 / 4 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul,
            show 2 * (w + 1) = w + w + 2 by omega, pow_add, pow_add, ← sq]
        have hcancel : (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w = 1 := by
          rw [← mul_pow]; norm_num
        rw [h1, h2]
        calc
          (2 : ℝ) ^ w * 4 * (((1 / 2 : ℝ) ^ w) ^ 2 * (1 / 4))
            = ((2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w) * (1 / 2 : ℝ) ^ w := by ring
          _ = (1 / 2 : ℝ) ^ w := by rw [hcancel, one_mul]

private lemma prod_log_le_self {n : ℕ} {L : ℝ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hlogb_pos : 0 < Real.logb 2 n) (hlogb_le_n : Real.logb 2 n ≤ (n : ℝ))
    (hL_cube : L ^ 3 = (n : ℝ) / Real.logb 2 n) :
    L * Real.logb 2 n ≤ (n : ℝ) := by
  have hcube : (L * Real.logb 2 n) ^ 3 ≤ (n : ℝ) ^ 3 := by
    rw [mul_pow, hL_cube]
    have h1 : (n : ℝ) / Real.logb 2 n * (Real.logb 2 n) ^ 3 =
        (n : ℝ) * (Real.logb 2 n) ^ 2 := by
      field_simp
    rw [h1]
    have h2 : (Real.logb 2 n) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  by_contra hlt
  push Not at hlt
  have : (n : ℝ) ^ 3 < (L * Real.logb 2 n) ^ 3 :=
    pow_lt_pow_left₀ hlt hn_pos.le (by norm_num)
  linarith

private lemma stepCostAB_bound (n : ℕ) (hn : 2 ^ 45 ≤ n) :
    let L : ℝ := ((n : ℝ) / Real.logb 2 n) ^ ((1 : ℝ) / 3)
    let s : ℕ := ⌊((n : ℝ) / (8 * Real.logb 2 n)) ^ ((2 : ℝ) / 3)⌋₊
    let b : ℕ := n / s
    let w : ℕ := ⌊L / 10⌋₊
    let p : ℕ := ⌊L * Real.logb 2 n / 3⌋₊
    2 ≤ s ∧ 0 < b ∧ s * b ≤ n ∧ 2 ≤ w ∧ 2 ≤ p ∧ 2 * p ≤ b ∧
    2 * (w * w) < s - 1 ∧
    (stepCostAB s b w p : ℝ) * Real.exp (2 * ((1 / 100 : ℝ) * L)) < 1 / 2 := by
  intro L s b w p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (2 : ℝ) ^ 45 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogb_ge : (45 : ℝ) ≤ Real.logb 2 n := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ 45) = 45 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    rw [← h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hn_ge
  have hlogb_pos : (0 : ℝ) < Real.logb 2 n := by linarith
  -- Upper bound logb 2 n ≤ 4 * √n using log(√n) ≤ √n
  have hlogb_le_sqrt : Real.logb 2 n ≤ 4 * Real.sqrt n := by
    have hsq : Real.log n = 2 * Real.log (Real.sqrt n) := by
      rw [Real.log_sqrt hn_pos.le]; ring
    have hle : Real.log (Real.sqrt n) ≤ Real.sqrt n :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)).trans (by linarith)
    rw [Real.logb, div_le_iff₀ hlog2_pos, hsq]
    nlinarith [Real.sqrt_nonneg n]
  have hlogb_le_n : Real.logb 2 n ≤ (n : ℝ) := by
    have hsqrt_le : 4 * Real.sqrt n ≤ (n : ℝ) := by
      have h1 : (16 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]
        have : (256 : ℝ) ≤ (2 : ℝ) ^ 45 := by norm_num
        linarith
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    linarith
  -- Lower bound L ≥ 100
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (div_pos hn_pos hlogb_pos) _
  have hL_cube : L ^ 3 = (n : ℝ) / Real.logb 2 n := by
    dsimp [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hn_pos hlogb_pos).le]
    norm_num
  have hL_ge : (100 : ℝ) ≤ L := by
    have h1 : (100 : ℝ) ^ 3 ≤ L ^ 3 := by
      rw [hL_cube, le_div_iff₀ hlogb_pos]
      have hsqrt_ge : (4 * 100 ^ 3 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]
        have : (4 * 100 ^ 3 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 45 := by norm_num
        linarith
      have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      nlinarith [Real.sqrt_nonneg n]
    by_contra hlt
    push Not at hlt
    have : L ^ 3 < (100 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hL_pos.le (by norm_num)
    linarith
  -- Relate ((n / (8 * logb 2 n))^(2/3)) = L^2 / 4
  have hS_eq : ((n : ℝ) / (8 * Real.logb 2 n)) ^ ((2 : ℝ) / 3) = L ^ 2 / 4 := by
    have h8 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsplit : (n : ℝ) / (8 * Real.logb 2 n) = ((n : ℝ) / Real.logb 2 n) / 8 := by ring
    rw [hsplit, Real.div_rpow (div_pos hn_pos hlogb_pos).le (by norm_num), h8]
    congr 1
    dsimp [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hn_pos hlogb_pos).le]
    norm_num
  -- Bounds on s, b, w, p
  have hs_le : (s : ℝ) ≤ L ^ 2 / 4 := by
    dsimp [s]; rw [hS_eq]
    exact Nat.floor_le (by positivity)
  have hs_gt : L ^ 2 / 4 - 1 < (s : ℝ) := by
    have h := Nat.lt_floor_add_one (L ^ 2 / 4)
    dsimp [s]; rw [hS_eq]; linarith
  have hs_ge2 : 2 ≤ s := by
    have : (2 : ℝ) < (s : ℝ) := by nlinarith
    exact_mod_cast this.le
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hb_ge_real : 4 * L * Real.logb 2 n - 1 ≤ (b : ℝ) := by
    have h1 : (n : ℝ) / (s : ℝ) - 1 ≤ (b : ℝ) := by
      have hdiv : n < (b + 1) * s := by
        dsimp [b]
        have := Nat.div_add_mod n s
        have := Nat.mod_lt n (show 0 < s by omega)
        nlinarith
      have hdiv' : (n : ℝ) ≤ ((b : ℝ) + 1) * (s : ℝ) := by exact_mod_cast hdiv.le
      have h2 := (div_le_iff₀ hs_pos).2 hdiv'
      linarith
    have h2 : 4 * L * Real.logb 2 n ≤ (n : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hs_pos]
      have hL3 : L ^ 3 * Real.logb 2 n = (n : ℝ) := by
        rw [hL_cube, div_mul_cancel₀ _ hlogb_pos.ne']
      nlinarith
    linarith
  have hb_pos : 0 < b := by
    have : (1 : ℝ) < (b : ℝ) := by nlinarith
    exact_mod_cast (show (0 : ℝ) < (b : ℝ) by linarith)
  have hsb : s * b ≤ n := by
    rw [mul_comm]; exact Nat.div_mul_le_self n s
  have hw_le : (w : ℝ) ≤ L / 10 := Nat.floor_le (by positivity)
  have hw_gt : L / 10 - 1 < (w : ℝ) := by
    have := Nat.lt_floor_add_one (L / 10); linarith
  have hw_ge10 : 10 ≤ w := by
    have : (9 : ℝ) < (w : ℝ) := by linarith
    have : 9 < w := by exact_mod_cast this
    omega
  have hp_le : (p : ℝ) ≤ L * Real.logb 2 n / 3 := Nat.floor_le (by positivity)
  have hp_gt : L * Real.logb 2 n / 3 - 1 < (p : ℝ) := by
    have := Nat.lt_floor_add_one (L * Real.logb 2 n / 3); linarith
  have hp_ge2 : 2 ≤ p := by
    have : (2 : ℝ) < (p : ℝ) := by nlinarith
    exact_mod_cast this.le
  have h8p_le_b : 8 * p ≤ b := by
    have : (8 * p : ℝ) ≤ (b : ℝ) := by nlinarith
    exact_mod_cast this
  have h2pb : 2 * p ≤ b := by omega
  have h16w2 : 16 * (w * w) ≤ s - 1 := by
    have h1 : (16 * (w * w) : ℝ) ≤ (s : ℝ) - 1 := by nlinarith
    have h2 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      simp [Nat.cast_sub (show 1 ≤ s by omega)]
    rw [← h2] at h1
    exact_mod_cast h1
  have h2w2 : 2 * (w * w) < s - 1 := by omega
  refine ⟨hs_ge2, hb_pos, hsb, by omega, hp_ge2, h2pb, h2w2, ?_⟩
  -- Bound the two parts of stepCostAB
  have hpos_part : (((w + 1) ^ 2 : ℕ) : ℝ) * ((2 * p : ℝ) / (b : ℝ)) ^ (w + 1) ≤
      (1 / 2 : ℝ) ^ w := stepCostAB_pos_le hb_pos hw_ge10 h8p_le_b
  have hp_le_n : (p : ℝ) ≤ (n : ℝ) := by
    have hLlog := prod_log_le_self hn_pos hlogb_pos hlogb_le_n hL_cube
    linarith
  have hneg_part : ((((p - 1) ^ w + 1) ^ 2 : ℕ) : ℝ) * (negCost w p (s - 1) : ℝ) ≤
      (1 / 2 : ℝ) ^ w :=
    stepCostAB_neg_le (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 45 by norm_num])
      hs_ge2 hp_le_n h16w2 (by nlinarith)
  -- Combine: stepCostAB ≤ 2 * (1/2)^w, and exp(L/50) * 2 * (1/2)^w < 1/2
  have hstep_le : (stepCostAB s b w p : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ w := by
    rw [stepCostAB_cast]
    linarith
  have hexp_lt : 2 * (1 / 2 : ℝ) ^ w * Real.exp (2 * ((1 / 100 : ℝ) * L)) < 1 / 2 :=
    exp_bound_ab w L hw_gt hL_ge hlog2_gt
  calc
    (stepCostAB s b w p : ℝ) * Real.exp (2 * ((1 / 100 : ℝ) * L))
      ≤ 2 * (1 / 2 : ℝ) ^ w * Real.exp (2 * ((1 / 100 : ℝ) * L)) :=
        mul_le_mul_of_nonneg_right hstep_le (Real.exp_pos _).le
    _ < 1 / 2 := hexp_lt

end AlonBoppana

/-! ### Main Alon–Boppana theorem -/

/-- **Alon–Boppana: monotone circuits for clique need exponential size.** There are `c > 0` and
`n₀` such that for every `n ≥ n₀`, with `s = ⌊(n / (8 log₂ n)) ^ (2/3)⌋`, every well-formed
monotone circuit (input, and, or gates) on `n ^ 2` adjacency bits that computes `CLIQUE(n, s)`
has at least `exp (c (n / log₂ n) ^ (1/3))` gates (N. Alon and R. B. Boppana, *The monotone
circuit complexity of Boolean functions*, Combinatorica 7 (1987), 1-22, Section 1, refining
Razborov's approximation method; logarithms base `2`). Their bound counts gates of fan-in two.
Inputs here are `var` gates of the list, so each gate references at most `g` distinct earlier
gates, and a circuit with `g` gates of any fan-in has a fan-in-two equivalent with at most
`g ^ 2` gates, which only changes `c`. -/
public theorem alon_boppana_monotone_clique :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ C : List (ACGate (n * n)), WellFormedCircuit C → IsMonotoneCircuit C →
        (∀ x : List Bool, x.length = n * n →
          ((circuitEval C (fun i => x.getD (i : ℕ) false)).getLast? = some true ↔
            cliqueOfSize n ⌊((n : ℝ) / (8 * Real.logb 2 n)) ^ ((2 : ℝ) / 3)⌋₊ x)) →
          Real.exp (c * ((n : ℝ) / Real.logb 2 n) ^ ((1 : ℝ) / 3)) ≤ C.length := by
  refine ⟨1 / 100, by norm_num, 2 ^ 45, fun n hn C hwf hm hC ↦ ?_⟩
  let L : ℝ := ((n : ℝ) / Real.logb 2 n) ^ ((1 : ℝ) / 3)
  let s : ℕ := ⌊((n : ℝ) / (8 * Real.logb 2 n)) ^ ((2 : ℝ) / 3)⌋₊
  let b : ℕ := n / s
  let w : ℕ := ⌊L / 10⌋₊
  let p : ℕ := ⌊L * Real.logb 2 n / 3⌋₊
  obtain ⟨hs, hb, hsb, hw, hp, h2pb, ht, hbound⟩ := stepCostAB_bound n hn
  have herr := error_is_large_ab hs hb hsb hw hp h2pb ht C hwf hm hC
  have herr' : (1 / 2 : ℝ) ≤ (C.length : ℝ) ^ 2 * (stepCostAB s b w p : ℝ) := by
    have h := (NNRat.cast_le (K := ℝ)).mpr herr
    simpa only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat, NNRat.cast_mul,
      NNRat.cast_pow, NNRat.cast_natCast] using h
  by_contra hlt
  push Not at hlt
  have hsq : (C.length : ℝ) ^ 2 < Real.exp (2 * ((1 / 100 : ℝ) * L)) := by
    rw [show 2 * ((1 / 100 : ℝ) * L) = (1 / 100 : ℝ) * L + (1 / 100 : ℝ) * L by ring,
      Real.exp_add, sq]
    exact mul_lt_mul'' hlt hlt (by positivity) (by positivity)
  have hstep_nn : (0 : ℝ) ≤ (stepCostAB s b w p : ℝ) := by positivity
  have hmul : (C.length : ℝ) ^ 2 * (stepCostAB s b w p : ℝ) ≤
      Real.exp (2 * ((1 / 100 : ℝ) * L)) * (stepCostAB s b w p : ℝ) :=
    mul_le_mul_of_nonneg_right hsq.le hstep_nn
  linarith

end MetaMathlibExt.Complexity.KeyTheorems.RazborovMonotoneClique
