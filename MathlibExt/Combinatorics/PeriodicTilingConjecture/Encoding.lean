/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Boolean
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.SudokuStructure

/-!
# Programming the Sudoku puzzle

Section 7 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024): Sudoku solutions with good columns are encoded, via the projective
duality between non-vertical lines of the board and points of `ℤ²`, as a weakly expressible
property of tuples of functions on `ℤ² × (ℤ/2ℤ)³`. Combined with Theorem 7.8 this gives an
aperiodic weakly expressible property (Theorem 4.16).

The boolean variables are indexed by `Option (Fin 2 × Fin s₀ × Fin N)`: the variable
`some (a, b, n)` is the bit `b` of the binary encoding of the cell value (`a = 1`) or of the
column permutation (`a = 0`) in column `n + 1` along the line through the point, and `none` is the
sign variable `α*` that symmetrizes the constraint set. Compared with the paper we also ask `α*`
to be invariant under the translations of `ℤ²`, which makes the sign normalization uniform.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open Function

namespace SudokuEncoding

/-- A compatible boolean representation restricts to a sub-tuple. -/
theorem rep_restrict {W W' : Type} {M : ℕ} {α : BGroup → W → ZMod (2 ^ M)}
    {a : W → ZMod (2 ^ M)} {b : ZMod (2 ^ M)} {β : BGroup → W → Bool}
    (h : CompatibleBooleanRep α a b β) (f : W' → W) :
    CompatibleBooleanRep (fun x i => α x (f i)) (fun i => a (f i)) b (fun x i => β x (f i)) :=
  ⟨h.1, fun x i => h.2.1 x (f i), fun x i => h.2.2.1 x (f i),
    fun x => funext fun i => congrFun (h.2.2.2.1 x) (f i),
    fun x => funext fun i => congrFun (h.2.2.2.2 x) (f i)⟩

/-- In a compatible boolean representation, equal values of `α` force equal boolean values. -/
theorem rep_beta_eq {W : Type} {M : ℕ}
    {α : BGroup → W → ZMod (2 ^ M)} {a : W → ZMod (2 ^ M)} {b : ZMod (2 ^ M)}
    {β : BGroup → W → Bool} (h : CompatibleBooleanRep α a b β) {x y : BGroup} {i : W}
    (hxy : α x i = α y i) : β x i = β y i := by
  have hb : b ≠ 0 := by
    rintro rfl
    simpa using h.1
  rw [h.2.1, h.2.1] at hxy
  cases hx : β x i <;> cases hy : β y i <;> simp_all

/-! ### General helpers -/

/-- Invariance under a translation `v` gives invariance under every integer multiple of `v`. -/
theorem apply_add_zsmul_of_periodic {G X : Type*} [AddCommGroup G] {f : G → X} {v : G}
    (h : ∀ x, f (x + v) = f x) (t : ℤ) (x : G) : f (x + t • v) = f x := by
  induction t using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih => rw [add_smul, one_smul, ← add_assoc, h, ih]
  | pred k ih =>
    rw [← h, ← ih x]
    congr 1
    rw [sub_smul, one_smul]
    abel

/-- Flipping every output bit by a fixed boolean preserves bijectivity. -/
theorem bijective_xor {α ι : Type*} {f : α → ι → Bool} (hf : Bijective f) (d : Bool) :
    Bijective (fun t i => xor d (f t i)) := by
  have hinv : Involutive (fun (v : ι → Bool) i => xor d (v i)) := fun v => by
    funext i
    simp
  exact hinv.bijective.comp hf

/-- `t ↦ c + t` is a bijection from `Fin q` onto `ℤ/qℤ`. -/
theorem bijective_intCast_add (q : ℕ) [NeZero q] (c : ℤ) :
    Bijective (fun t : Fin q => (((c + ((t : ℕ) : ℤ) : ℤ)) : ZMod q)) := by
  have hcast : Bijective (fun t : Fin q => (((t : ℕ) : ℤ) : ZMod q)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun s t hst => ?_, by simp⟩
    have h := congrArg ZMod.val hst
    simp only [Int.cast_natCast, ZMod.val_natCast_of_lt s.isLt,
      ZMod.val_natCast_of_lt t.isLt] at h
    exact Fin.ext h
  have := (Equiv.addLeft (c : ZMod q)).bijective.comp hcast
  simpa [comp_def] using this

/-- The class `S[N]` only depends on the values at `1, …, N`. -/
theorem inS_congr {s₀ N : ℕ} {g g' : ℕ → ZMod (2 ^ s₀)} (hg : InS s₀ N g)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ N → g n = g' n) : InS s₀ N g' := by
  obtain ⟨a, b, c, hc, hg⟩ := hg
  exact ⟨a, b, c, hc, fun n h1 h2 => (h n h1 h2).symm.trans (hg n h1 h2)⟩

/-- If every window `g m, …, g (m + q - 1)` of length `q` runs bijectively through `ℤ/qℤ`, then
`g` is the reduction modulo `q` followed by a permutation of `ℤ/qℤ` (cf. Example 4.9). -/
theorem exists_perm_of_window {q : ℕ} [NeZero q] (g : ℤ → ZMod q)
    (h : ∀ m : ℤ, Bijective (fun t : Fin q => g (m + (t : ℕ)))) :
    ∃ σ : Equiv.Perm (ZMod q), ∀ m : ℤ, σ m = g m := by
  have hq : 0 < q := NeZero.pos q
  have hper : ∀ m, g (m + q) = g m := by
    intro m
    obtain ⟨t, ht⟩ := (h m).2 (g (m + q))
    have htq := t.isLt
    rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | h0
    · simpa [h0] using ht.symm
    · exfalso
      have key : (⟨(t : ℕ) - 1, by omega⟩ : Fin q) = ⟨q - 1, by omega⟩ := by
        apply (h (m + 1)).1
        have e1 : m + 1 + (((t : ℕ) - 1 : ℕ) : ℤ) = m + (t : ℕ) := by
          push_cast [Nat.cast_sub h0]; ring
        have e2 : m + 1 + ((q - 1 : ℕ) : ℤ) = m + q := by
          push_cast [Nat.cast_sub hq]; ring
        simp only [e1, e2, ht]
      have := congrArg Fin.val key
      simp only at this
      omega
  have hbij : Bijective (fun r : ZMod q => g ((r.val : ℕ) : ℤ)) := by
    have hval : Bijective (fun r : ZMod q => (⟨r.val, ZMod.val_lt r⟩ : Fin q)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun r s hrs => ZMod.val_injective q (congrArg Fin.val hrs), by simp⟩
    have := (h 0).comp hval
    simpa [comp_def] using this
  refine ⟨Equiv.ofBijective _ hbij, fun m => ?_⟩
  simp only [Equiv.ofBijective_apply]
  rw [ZMod.val_intCast]
  have := apply_add_zsmul_of_periodic hper (m / q) (m % q)
  rw [smul_eq_mul] at this
  rw [← this, mul_comm]
  congr 1
  exact Int.emod_add_mul_ediv m q

/-! ### Closure helpers for weak expressibility -/

/-- A finite conjunction of weakly expressible properties is weakly expressible. -/
theorem weaklyExpressible_forall {G H ι : Type*} [AddCommGroup G] [AddCommGroup H] [Finite ι]
    {P : ι → (G → H) → Prop} (hP : ∀ i, WeaklyExpressible (P i)) :
    WeaklyExpressible (fun α => ∀ i, P i α) := by
  have := Fintype.ofFinite ι
  have key : ∀ l : List ι, WeaklyExpressible (fun α => ∀ i ∈ l, P i α) := by
    intro l
    induction l with
    | nil => exact (expressible_true (G := G) (H := H)).weaklyExpressible.congr (by simp)
    | cons i l ih => exact ((hP i).and ih).congr (by simp)
  exact (key Finset.univ.toList).congr (by simp)

/-- Invariance of one coordinate of a tuple under a translation is weakly expressible. -/
theorem weaklyExpressible_coord_periodic {G W : Type*} [AddCommGroup G] {M : ℕ} (v : G)
    (w : W) : WeaklyExpressible (fun α : G → W → ZMod (2 ^ M) => ∀ x, α (x + v) w = α x w) :=
  ((expressible_periodic (H := ZMod (2 ^ M)) v).weaklyExpressible.comp_surjective
    (Pi.evalAddMonoidHom (fun _ : W => ZMod (2 ^ M)) w)
    (fun c => ⟨fun _ => c, rfl⟩)).congr (fun _ => Iff.rfl)

/-- A boolean periodized permutation property of a sub-tuple, selected by an injective map of
indices, is weakly expressible (Proposition 6.9 with Lemma 4.22(i)). -/
theorem weaklyExpressible_boolPerm_sub {W : Type*} {M L : ℕ} (hM : 2 ≤ M) (v : BGroup)
    (f : Fin L → W) (hf : Injective f) :
    WeaklyExpressible
      (fun α : BGroup → W → ZMod (2 ^ M) => BoolPerm v (fun x i => α x (f i))) := by
  let φ : (W → ZMod (2 ^ M)) →+ (Fin L → ZMod (2 ^ M)) :=
    { toFun := fun g i => g (f i), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Surjective φ := fun g => ⟨extend f g 0, funext fun i => hf.extend_apply g 0 i⟩
  exact ((weaklyExpressible_boolPerm (W := L) v hM).comp_surjective φ hφ).congr
    (fun _ => Iff.rfl)

/-! ### The encoding -/

variable (s₀ N : ℕ)

/-- The index set `{0, 1} × {0, …, s₀ - 1} × {1, …, N}` of the boolean variables `ω_{a,b,n}`
(columns are shifted by one: `n : Fin N` stands for column `n + 1`). -/
abbrev Idx : Type := Fin 2 × Fin s₀ × Fin N

/-- A binary encoding `{0,1}^{s₀} → ℤ/qℤ`, `q = 2^s₀`; any bijection serves. -/
noncomputable def enc : (Fin s₀ → Bool) ≃ ZMod (2 ^ s₀) :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

/-- The column `n ∈ {1, …, N}` of the board, as an element of `Fin N`. -/
def idx [NeZero N] (n : ℕ) : Fin N := ⟨(n - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- For a column `1 ≤ n ≤ N`, the index `idx N n` stands for column `n`. -/
theorem idx_cast [NeZero N] {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ N) :
    (((idx N n : ℕ) : ℤ) + 1) = n := by
  simp only [idx]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The value `B(ω_{a,0,n}, …, ω_{a,s₀-1,n})` encoded by a boolean tuple. -/
noncomputable def col (ω : Idx s₀ N → Bool) (a : Fin 2) (n : Fin N) : ZMod (2 ^ s₀) :=
  enc s₀ (fun b => ω (a, b, n))

/-- The constraint set `Ω`: (i) the encoded cell values along the line form an element of
`S[N]`; (ii) the encoded cell value equals the encoded permutation value where the latter is
non-zero. -/
def Omega [NeZero N] : Set (Idx s₀ N → Bool) :=
  {ω | InS s₀ N (fun n => col s₀ N ω 1 (idx N n)) ∧
    ∀ n, col s₀ N ω 0 n ≠ 0 → col s₀ N ω 1 n = col s₀ N ω 0 n}

/-- The symmetrized constraint set `Ω̃`: a tuple `(ω*, ω)` lies in `Ω̃` if `R_{ω*}(ω) ∈ Ω`. -/
def OmegaT [NeZero N] : Set (Option (Idx s₀ N) → Bool) :=
  {ω | (fun k => xor (ω none) (ω (some k))) ∈ Omega s₀ N}

/-- The symmetrized constraint set `Ω̃` is invariant under flipping every variable. -/
theorem omegaT_symm [NeZero N] : ∀ y ∈ OmegaT s₀ N, (fun i => !y i) ∈ OmegaT s₀ N := by
  intro y hy
  simpa [OmegaT] using hy

/-- The direction `((-n, 1), 0)` along which the variables of column `n` are invariant. -/
def vdir (n : ℕ) : BGroup := (-((n : ℤ) + 1), 1, 0)

/-- The direction `((1, 0), 0)`. -/
def e1 : BGroup := (1, 0, 0)

/-- The direction `((0, 1), 0)`. -/
def e2 : BGroup := (0, 1, 0)

/-- The property `S` encoding Sudoku solutions with good columns: (a) `P_Ω̃`; (b) invariance of
the variables of column `n` along `((-n, 1), 0)` and of `α*` along `ℤ²`; (c) the permutation
variables of each column form a boolean periodized permutation along `((1, 0), 0)`. -/
def SudokuProp (M : ℕ) [NeZero N] (α : BGroup → Option (Idx s₀ N) → ZMod (2 ^ M)) : Prop :=
  PropOmega (OmegaT s₀ N) α ∧
    (∀ k : Idx s₀ N, ∀ x, α (x + vdir (k.2.2 : ℕ)) (some k) = α x (some k)) ∧
    (∀ x, α (x + e1) none = α x none) ∧ (∀ x, α (x + e2) none = α x none) ∧
    ∀ n : Fin N, BoolPerm e1 (fun x (b : Fin s₀) => α x (some (0, b, n)))

/-- The property `S` is weakly expressible (Proposition 6.7, Corollary 5.4, Proposition 6.9 and
Lemma 4.22). -/
theorem weaklyExpressible_sudokuProp (M : ℕ) [NeZero N]
    (hM : 2 * Fintype.card (Option (Idx s₀ N)) + 4 < 2 ^ M) (hM2 : 2 ≤ M) :
    WeaklyExpressible (SudokuProp s₀ N M) := by
  have hA := weaklyExpressible_propOmega (M := M) (OmegaT s₀ N) (omegaT_symm s₀ N) hM
  have hB := weaklyExpressible_forall (fun k : Idx s₀ N =>
    weaklyExpressible_coord_periodic (M := M) (vdir (k.2.2 : ℕ)) (some k))
  have hB1 := weaklyExpressible_coord_periodic (M := M) (W := Option (Idx s₀ N)) e1 none
  have hB2 := weaklyExpressible_coord_periodic (M := M) (W := Option (Idx s₀ N)) e2 none
  have hC := weaklyExpressible_forall (fun n : Fin N =>
    weaklyExpressible_boolPerm_sub (W := Option (Idx s₀ N)) hM2 e1
      (fun b : Fin s₀ => some ((0 : Fin 2), b, n)) (fun b b' h => by simpa using h))
  exact (hA.and (hB.and (hB1.and (hB2.and hC)))).congr (fun _ => Iff.rfl)

/-! ### Existence: the standard Sudoku solution -/

/-- The bit `ε ∈ ℤ/2ℤ` as a boolean. -/
def bit (ε : ZMod 2) : Bool := decide (ε = 1)

/-- Adding `1` in `ℤ/2ℤ` flips the bit. -/
theorem bit_add_one (ε : ZMod 2) : bit (ε + 1) = !bit ε := by
  fin_cases ε <;> decide

/-- Adjoining a sign variable `c` to a boolean tuple, the other variables being flipped by `c`. -/
def lift {K : Type*} (c : Bool) (β : K → Bool) : Option K → Bool
  | none => c
  | some k => xor c (β k)

/-- The encoding (7.5), (7.6) of the standard Sudoku solution `F (n, m) = f_q(m)`, whose column
permutations are the identity, at the point `(i, j)` of `ℤ²`. -/
noncomputable def stdBeta (i j : ℤ) (k : Idx s₀ N) : Bool :=
  (enc s₀).symm (if k.1 = 0 then ((j * ((k.2.2 : ℕ) + 1 : ℤ) + i : ℤ) : ZMod (2 ^ s₀))
    else fq s₀ (j * ((k.2.2 : ℕ) + 1 : ℤ) + i)) k.2.1

/-- The normalized boolean tuple `α̃` of the standard solution. -/
noncomputable def stdTilde (x : BGroup) : Option (Idx s₀ N) → Bool :=
  lift (bit x.2.2.1) (stdBeta s₀ N x.1 x.2.1)

/-- The tuple of functions `α` of the standard solution. -/
noncomputable def stdAlpha (M : ℕ) (x : BGroup) (w : Option (Idx s₀ N)) : ZMod (2 ^ M) :=
  if stdTilde s₀ N x w then 1 else 0

/-- The standard tuple is compatible boolean, with normalization `α̃`. -/
theorem stdAlpha_rep {M : ℕ} (hM : 1 ≤ M) :
    CompatibleBooleanRep (stdAlpha s₀ N M) 0 1 (stdTilde s₀ N) := by
  refine ⟨?_, fun x i => by simp [stdAlpha], fun x i => ?_, fun x => ?_, fun x => ?_⟩
  · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
    exact odd_one
  · cases i <;> simp [stdTilde, lift, be, bit_add_one]
  · funext i; cases i <;> simp [stdTilde, lift, be']
  · funext i; cases i <;> simp [stdTilde, lift, be'']

/-- The normalized standard tuple takes values in `Ω̃` (properties I and II). -/
theorem stdTilde_mem [NeZero N] (x : BGroup) : stdTilde s₀ N x ∈ OmegaT s₀ N := by
  have hx : (fun k => xor (stdTilde s₀ N x none) (stdTilde s₀ N x (some k))) =
      stdBeta s₀ N x.1 x.2.1 := by
    funext k
    simp [stdTilde, lift]
  simp only [OmegaT, Set.mem_ofPred_eq, hx]
  refine ⟨?_, fun n hn => ?_⟩
  · refine inS_congr (isSudoku_standard (s₀ := s₀) (N := N) x.1 x.2.1) fun n hn1 hn2 => ?_
    simp [col, stdBeta, idx_cast N hn1 hn2]
  · simp only [col, stdBeta, Fin.isValue, ↓reduceIte, Equiv.apply_symm_apply, ne_eq,
      one_ne_zero] at hn ⊢
    exact fq_eq_cast_of_cast_ne_zero hn

/-- The standard tuple has the property `S`, so `S` is satisfiable. -/
theorem stdAlpha_sudokuProp {M : ℕ} (hM : 1 ≤ M) [NeZero N] :
    SudokuProp s₀ N M (stdAlpha s₀ N M) := by
  have hrep := stdAlpha_rep s₀ N hM
  refine ⟨⟨0, 1, stdTilde s₀ N, hrep, stdTilde_mem s₀ N⟩, fun k x => ?_, fun x => ?_,
    fun x => ?_, fun n => ?_⟩
  · obtain ⟨a, b, n⟩ := k
    simp only [stdAlpha, stdTilde, lift, stdBeta, vdir, Prod.fst_add, Prod.snd_add, add_zero]
    have e : (x.2.1 + 1) * ((n : ℕ) + 1 : ℤ) + (x.1 + -((n : ℕ) + 1)) =
        x.2.1 * ((n : ℕ) + 1 : ℤ) + x.1 := by ring
    rw [e]
  · simp only [stdAlpha, stdTilde, lift, e1, Prod.snd_add, add_zero]
    rfl
  · simp only [stdAlpha, stdTilde, lift, e2, Prod.snd_add, add_zero]
    rfl
  · refine ⟨_, _, _, rep_restrict hrep (fun b : Fin s₀ => some ((0 : Fin 2), b, n)), fun x => ?_⟩
    have h := bijective_xor ((enc s₀).symm.bijective.comp
      (bijective_intCast_add (2 ^ s₀) (x.2.1 * ((n : ℕ) + 1 : ℤ) + x.1))) (bit x.2.2.1)
    convert h using 3 with t b
    simp [stdTilde, lift, stdBeta, e1]
    ring_nf

/-! ### Aperiodicity -/

/-- If no Sudoku solution with good columns on a board of width `N` is periodic, then no tuple
with the property `S` is periodic: such a tuple decodes to a Sudoku solution with good columns, and
invariance of the tuple under a subgroup of finite index makes every column of that solution
periodic. -/
theorem sudokuProp_not_periodic {M : ℕ} [NeZero N] (hs : 1 ≤ s₀) (hM : 2 ≤ M)
    (hnp : ∀ F : ℕ → ℤ → ZMod (2 ^ s₀), IsSudoku s₀ N F → HasGoodColumns s₀ N F →
      ¬ IsPeriodicSudoku N F)
    (α : BGroup → Option (Idx s₀ N) → ZMod (2 ^ M)) (hS : SudokuProp s₀ N M α) :
    ¬ IsPeriodicFun α := by
  rintro ⟨Λ, hΛ, hper⟩
  obtain ⟨⟨a, b, βt, hrep, hΩ⟩, hb, h1, h2, hc⟩ := hS
  have hnone1 : ∀ x, βt (x + e1) none = βt x none := fun x =>
    rep_beta_eq hrep (h1 x)
  have hnone2 : ∀ x, βt (x + e2) none = βt x none := fun x =>
    rep_beta_eq hrep (h2 x)
  set c₀ := βt 0 none with hc₀
  have hconst : ∀ i j : ℤ, βt (i, j, 0) none = c₀ := by
    intro i j
    have e : ((i, j, 0) : BGroup) = 0 + i • e1 + j • e2 := by
      simp [e1, e2]
    have p2 := apply_add_zsmul_of_periodic (f := fun y => βt y none) hnone2 j (0 + i • e1)
    have p1 := apply_add_zsmul_of_periodic (f := fun y => βt y none) hnone1 i 0
    beta_reduce at p1 p2
    rw [e, p2, p1]
  -- the decoded boolean tuple at each point of `ℤ²`
  let β : ℤ → ℤ → Idx s₀ N → Bool := fun i j k => xor c₀ (βt (i, j, 0) (some k))
  have hβΩ : ∀ i j, β i j ∈ Omega s₀ N := by
    intro i j
    have := hΩ (i, j, 0)
    simp only [OmegaT, Set.mem_ofPred_eq] at this
    rwa [hconst] at this
  have hline : ∀ (a : Fin 2) (b : Fin s₀) (n : Fin N) (i j : ℤ),
      βt (i, j, 0) (some (a, b, n)) = βt (i + j * ((n : ℕ) + 1 : ℤ), 0, 0) (some (a, b, n)) := by
    intro a b n i j
    have hk : ∀ x, βt (x + vdir (n : ℕ)) (some (a, b, n)) = βt x (some (a, b, n)) := fun x =>
      rep_beta_eq hrep (hb (a, b, n) x)
    have := apply_add_zsmul_of_periodic (f := fun y => βt y (some (a, b, n))) hk j
      (i + j * ((n : ℕ) + 1 : ℤ), 0, 0)
    beta_reduce at this
    have e : ((i + j * ((n : ℕ) + 1 : ℤ), 0, 0) : BGroup) + j • vdir (n : ℕ) = (i, j, 0) :=
      Prod.ext (by simp only [vdir, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
        (by simp [vdir])
    rw [← this, e]
  -- the decoded board: `a = 1` gives the Sudoku solution, `a = 0` the column permutations
  let F : Fin 2 → ℕ → ℤ → ZMod (2 ^ s₀) := fun a n m => col s₀ N (β m 0) a (idx N n)
  have hsud : IsSudoku s₀ N (F 1) := by
    intro i j
    refine inS_congr (hβΩ i j).1 fun n hn1 hn2 => ?_
    simp only [F, col, β]
    congr 1
    funext b
    rw [hline 1 b (idx N n) i j, idx_cast N hn1 hn2, add_comm i]
  have hgood : HasGoodColumns s₀ N (F 1) := by
    intro n hn1 hn2
    have hwin : ∀ m : ℤ, Bijective (fun t : Fin (2 ^ s₀) => F 0 n (m + (t : ℕ))) := by
      intro m
      obtain ⟨a', b', β', hrep', hbij⟩ := hc (idx N n)
      have : Nonempty (Fin s₀) := ⟨⟨0, hs⟩⟩
      have hrep0 := rep_restrict hrep (fun i : Fin s₀ => some ((0 : Fin 2), i, idx N n))
      have hb' : Bijective (fun t : Fin (2 ^ s₀) => fun i =>
          xor c₀ (βt ((m, 0, 0) + (t : ℕ) • e1) (some (0, i, idx N n)))) := by
        rcases hrep0.eq_or_eq_not hM hrep' with h | h
        · subst h
          exact bijective_xor (hbij (m, 0, 0)) c₀
        · subst h
          have := bijective_xor (hbij (m, 0, 0)) (!c₀)
          convert this using 3
          simp
      have e : (fun t : Fin (2 ^ s₀) => F 0 n (m + (t : ℕ))) = enc s₀ ∘ (fun (t : Fin (2 ^ s₀)) i =>
          xor c₀ (βt ((m, 0, 0) + (t : ℕ) • e1) (some (0, i, idx N n)))) := by
        funext t
        simp [F, col, β, e1]
      rw [e]
      exact (enc s₀).bijective.comp hb'
    obtain ⟨σ, hσ⟩ := exists_perm_of_window (F 0 n) hwin
    refine ⟨σ, fun m hm => ?_⟩
    rw [hσ] at hm ⊢
    exact (hβΩ m 0).2 (idx N n) hm
  apply hnp (F 1) hsud hgood
  intro n hn1 hn2
  have hidx := hΛ.index_ne_zero
  refine ⟨(Λ.index : ℤ), by exact_mod_cast hidx, fun m => ?_⟩
  have hmem : (((Λ.index : ℤ), 0, 0) : BGroup) ∈ Λ := by
    have := Λ.nsmul_index_mem e1
    simpa [e1] using this
  simp only [F, col, β]
  congr 1
  funext b
  congr 1
  have := congrFun (hper (m, 0, 0) _ hmem) (some (1, b, idx N n))
  have := rep_beta_eq hrep this
  simpa using this

end SudokuEncoding

/-- **Weakly expressing aperiodicity** (Greenfeld–Tao, Theorem 4.16, with `G₁ = (ℤ/2ℤ)³`): some
weakly expressible property of tuples of functions `ℤ² × (ℤ/2ℤ)³ → ℤ/2^Mℤ` is aperiodic. -/
theorem exists_weaklyExpressible_aperiodic :
    ∃ (W : Type) (_ : Fintype W) (M : ℕ) (P : (BGroup → W → ZMod (2 ^ M)) → Prop),
      WeaklyExpressible P ∧ IsAperiodicProperty P := by
  obtain ⟨s₀, hs, hnp⟩ := sudoku_not_periodic
  let N := 2 ^ (2 * s₀)
  have : NeZero N := ⟨by positivity⟩
  let W := Option (SudokuEncoding.Idx s₀ N)
  let M := 2 * Fintype.card W + 5
  have hM : 2 * Fintype.card W + 4 < 2 ^ M :=
    lt_of_lt_of_le (by omega : 2 * Fintype.card W + 4 < M) Nat.lt_two_pow_self.le
  refine ⟨W, inferInstance, M, SudokuEncoding.SudokuProp s₀ N M,
    SudokuEncoding.weaklyExpressible_sudokuProp s₀ N M hM (by omega),
    ⟨_, SudokuEncoding.stdAlpha_sudokuProp s₀ N (by omega)⟩, fun α hα => ?_⟩
  exact SudokuEncoding.sudokuProp_not_periodic s₀ N hs (by omega) hnp α hα

end MathlibExt.Combinatorics.PeriodicTiling
